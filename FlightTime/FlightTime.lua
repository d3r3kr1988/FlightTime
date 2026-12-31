-- FlightTime 1.3.0
-- WoW Forever client 16001
-- Lua 5.1 compatible

local ADDON = ...
local PREFIX = "FLIGHTTIME"
local VERSION = "1.3.0"
local DB_VERSION = 4

--------------------------------------------------
-- CONSTANTS
--------------------------------------------------

local MIN_FLIGHT_TIME = 5
local MAX_FLIGHT_TIME = 7200

-- Fallback estimate used until enough of your own flights exist to
-- calibrate a per-continent value: seconds per normalized taxi-map unit.
local DEFAULT_SECONDS_PER_MAP_UNIT = 1200
local ESTIMATE_MULTIPLIER = 1.18
local CALIBRATION_MIN_ROUTES = 3
local MIN_ESTIMATE = 15

local SELECT_WINDOW = 15       -- seconds a taxi selection stays valid
local MONITOR_INTERVAL = 0.1   -- taxi state polling (only while needed)
local TIMER_INTERVAL = 0.25    -- timer window refresh
local END_GRACE = 2            -- seconds off-taxi before a flight ends
local MAX_HOPS = 12
local PATH_MATCH_SQ = 0.00001  -- squared tolerance when matching hop ends to nodes

local MAX_NAME_LENGTH = 60
local MAX_ID_LENGTH = 80
local MAX_MESSAGE_LENGTH = 240

local COMMUNITY_MAX_ROUTES = 2000
local COMMUNITY_MAX_PER_SENDER = 600
local COMMUNITY_MAX_AGE = 90 * 86400
local PLAUSIBLE_DEVIATION = 0.4

local SEND_INTERVAL = 0.25
local SYNC_COOLDOWN = 60
local RATE_WINDOW = 30
local RATE_MAX = 200

local ANNOUNCE_COOLDOWN = 5

--------------------------------------------------
-- STATE
--------------------------------------------------

local wipe = wipe or function(t)
    for k in pairs(t) do
        t[k] = nil
    end
end

local BACKDROP_TEMPLATE = BackdropTemplateMixin and "BackdropTemplate" or nil

local playerName
local playerRealm
local characterKey
local dbReady = false

-- Not saved: resets every login.
local session = { seconds = 0, flights = 0 }

-- Last taxi selection (TakeTaxiNode) and the active flight.
local sel = {}
local flight = {}

local pendingOrigin
local pendingOriginName

-- Taxi node cache (rebuilt in place whenever the taxi map opens).
local nodeCache = {}
local nodeByID = {}
local nodeByName = {}
local nodeCount = 0
local cacheContinent = 0

-- Resolved multi-hop path for the most recently inspected destination.
local path = { n = 0, len = nil, dest = nil, idsOK = false, src = {}, dst = {} }

local calibration = {}
local calibrationDirty = true

-- Reusable scratch tables (avoid per-call garbage).
local scratch = {}
local valuesBuf = {}
local fieldBuf = {}

-- Community bookkeeping (rebuilt at login).
local senderCount = {}
local rateState = {}
local communityCount = 0

-- Share queue.
local sendQueue = {}
local sendHead = 1
local sendCount = 0
local sendSent = 0
local sendAccum = 0
local lastSync

local timerFrame
local dataFrame
local timerEnabled = true
local previewMode = false
local timerAccum = 0
local lastElapsed
local lastRemaining
local barOver
local lastAnnounce

local tooltipHooked = false
local taxiSelectionHooked = false

-- Frames that only run OnUpdate while they are shown.
local monitorFrame = CreateFrame("Frame")
monitorFrame:Hide()

local senderFrame = CreateFrame("Frame")
senderFrame:Hide()

--------------------------------------------------
-- GENERAL HELPERS
--------------------------------------------------

local function Print(message)
    if DEFAULT_CHAT_FRAME then
        DEFAULT_CHAT_FRAME:AddMessage(
            "|cff66ccffFlightTime:|r " .. tostring(message)
        )
    end
end

local function Debug(message)
    if FlightTimeDB and FlightTimeDB.settings and FlightTimeDB.settings.debug then
        Print("|cff999999[debug] " .. tostring(message) .. "|r")
    end
end

local function FormatTime(seconds)
    seconds = math.max(0, math.floor((tonumber(seconds) or 0) + 0.5))

    local hours = math.floor(seconds / 3600)
    local minutes = math.floor((seconds % 3600) / 60)
    local remaining = seconds % 60

    if hours > 0 then
        return string.format("%d:%02d:%02d", hours, minutes, remaining)
    end

    return string.format("%d:%02d", minutes, remaining)
end

local function GetNow()
    return GetTime()
end

-- Strips characters that are unsafe in chat or in our delimited formats
-- and truncates on a UTF-8 character boundary.
local function CleanName(name)
    if type(name) ~= "string" then
        return "Unknown"
    end

    name = string.gsub(name, "%c", " ")
    name = string.gsub(name, "[|~]", "")

    if #name > MAX_NAME_LENGTH then
        local cut = MAX_NAME_LENGTH
        local b = string.byte(name, cut + 1)

        while cut > 0 and b and b >= 128 and b < 192 do
            cut = cut - 1
            b = string.byte(name, cut + 1)
        end

        name = string.sub(name, 1, cut)
    end

    if name == "" then
        return "Unknown"
    end

    return name
end

local function RouteKey(origin, destination)
    return tostring(origin) .. ">" .. tostring(destination)
end

local function RouteLabel(origin, destination)
    return tostring(origin or "Unknown") ..
        " -> " .. tostring(destination or "Unknown")
end

local function Clamp(value, low, high, default)
    value = tonumber(value)

    if not value then
        return default
    end

    if value < low then
        return low
    end

    if value > high then
        return high
    end

    return value
end

-- Calls fn under pcall and returns its first two results (nil on error
-- or when the API does not exist on this client).
local function Safe(fn, ...)
    if not fn then
        return nil
    end

    local ok, a, b = pcall(fn, ...)

    if ok then
        return a, b
    end

    return nil
end

-- Splits str on a plain separator into out (wiped first). Empty fields
-- are preserved. Returns the field count, or maxFields + 1 if there are
-- more than maxFields fields.
local function SplitFields(str, sep, out, maxFields)
    wipe(out)

    local n = 0
    local start = 1

    while true do
        n = n + 1

        if n > maxFields then
            return n
        end

        local s, e = string.find(str, sep, start, true)

        if not s then
            out[n] = string.sub(str, start)
            return n
        end

        out[n] = string.sub(str, start, s - 1)
        start = e + 1
    end
end

local function IsValidID(value)
    return type(value) == "string"
        and #value > 0
        and #value <= MAX_ID_LENGTH
        and not string.find(value, "[%c|~]")
end

-- The instance/map ID is stable per continent, unlike the world-map ID
-- of whatever zone the player happens to be standing in.
local function GetContinentID()
    if GetInstanceInfo then
        local ok, _, _, _, _, _, _, _, id = pcall(GetInstanceInfo)

        if ok and tonumber(id) then
            return tonumber(id)
        end
    end

    return 0
end

local function CalculateMedian(values, n)
    if not values or not n or n < 1 then
        return nil
    end

    wipe(scratch)

    for i = 1, n do
        scratch[i] = values[i]
    end

    table.sort(scratch)

    if n % 2 == 1 then
        return scratch[(n + 1) / 2]
    end

    return (scratch[n / 2] + scratch[n / 2 + 1]) / 2
end

--------------------------------------------------
-- DATABASE
--------------------------------------------------

-- Pre-1.3 builds built node IDs as "<worldMapID>:<name>", which changed
-- with the player's location. Those records cannot be matched reliably.
local function IsLegacyID(value)
    return type(value) == "string" and string.find(value, "^%d+:") ~= nil
end

local function IsLegacyRecord(record)
    return type(record) == "table"
        and IsLegacyID(record.origin)
        and IsLegacyID(record.destination)
end

local function MigrateDatabase()
    local db = FlightTimeDB

    if (tonumber(db.version) or 0) >= DB_VERSION then
        return
    end

    -- Personal routes with unstable IDs are parked and converted lazily
    -- as each continent's taxi map is opened (see MigrateLegacyRoutes).
    local legacy = type(db.legacyRoutes) == "table" and db.legacyRoutes or {}

    for key, record in pairs(db.routes) do
        if IsLegacyRecord(record) then
            legacy[key] = record
            db.routes[key] = nil
        end
    end

    -- Community records with those IDs are unusable and re-shareable.
    for key, record in pairs(db.community) do
        if IsLegacyRecord(record) then
            db.community[key] = nil
        end
    end

    if next(legacy) then
        db.legacyRoutes = legacy
    end

    db.version = DB_VERSION
    calibrationDirty = true
end

local function InitializeDatabase()
    if dbReady then
        return
    end

    if type(FlightTimeDB) ~= "table" then
        FlightTimeDB = {}
    end

    local db = FlightTimeDB

    if type(db.routes) ~= "table" then
        db.routes = {}
    end

    if type(db.community) ~= "table" then
        db.community = {}
    end

    if type(db.characters) ~= "table" then
        db.characters = {}
    end

    if type(db.settings) ~= "table" then
        db.settings = {}
    end

    MigrateDatabase()

    local s = db.settings

    if s.timerEnabled == nil then
        s.timerEnabled = true
    end

    if s.timerLocked == nil then
        s.timerLocked = false
    end

    if s.timerScale == nil then
        s.timerScale = 1
    end

    if s.timerAlpha == nil then
        s.timerAlpha = 1
    end

    if s.alertSeconds == nil then
        s.alertSeconds = 10
    end

    if s.announceChannel == nil then
        s.announceChannel = "AUTO"
    end

    timerEnabled = s.timerEnabled ~= false
    dbReady = true
end

local function InitializeCharacter()
    playerName = UnitName("player") or "Unknown"
    playerRealm = GetRealmName() or "Unknown"
    characterKey = playerRealm .. "-" .. playerName

    local characters = FlightTimeDB.characters

    if type(characters[characterKey]) ~= "table" then
        characters[characterKey] = {}
    end

    local stats = characters[characterKey]

    stats.totalSeconds = tonumber(stats.totalSeconds) or 0
    stats.completedFlights = tonumber(stats.completedFlights) or 0
    stats.longestFlight = tonumber(stats.longestFlight) or 0
    stats.interruptedFlights = tonumber(stats.interruptedFlights) or 0

    -- Session counters used to be saved (and therefore never reset).
    stats.sessionSeconds = nil
    stats.sessionFlights = nil
end

local function GetCharacterStats()
    if not characterKey then
        return nil
    end

    return FlightTimeDB.characters[characterKey]
end

--------------------------------------------------
-- ROUTE DATA
--------------------------------------------------

local function GetPersonalRoute(origin, destination)
    if not origin or not destination then
        return nil
    end

    return FlightTimeDB.routes[RouteKey(origin, destination)]
end

local function GetCommunityRoute(origin, destination)
    if not origin or not destination then
        return nil
    end

    return FlightTimeDB.community[RouteKey(origin, destination)]
end

-- Returns count, min, max of the numeric samples in a route record.
local function SampleStats(samples)
    if type(samples) ~= "table" then
        return 0
    end

    local n = 0
    local low
    local high

    for i = 1, #samples do
        local v = tonumber(samples[i])

        if v then
            n = n + 1

            if not low or v < low then
                low = v
            end

            if not high or v > high then
                high = v
            end
        end
    end

    return n, low, high
end

local function AddRouteSample(record, duration)
    if type(record.samples) ~= "table" then
        record.samples = {}
    end

    table.insert(record.samples, duration)

    while #record.samples > 9 do
        table.remove(record.samples, 1)
    end

    record.sampleCount = (tonumber(record.sampleCount) or 0) + 1
    record.duration = CalculateMedian(record.samples, #record.samples)
    record.updated = time()
end

local function SaveRoute(
    origin,
    destination,
    originName,
    destinationName,
    duration,
    continent,
    distance
)
    if not origin or not destination or origin == destination then
        return
    end

    duration = tonumber(duration)

    if not duration or duration < MIN_FLIGHT_TIME or duration > MAX_FLIGHT_TIME then
        return
    end

    local key = RouteKey(origin, destination)
    local record = FlightTimeDB.routes[key]

    if type(record) ~= "table" then
        record = {
            origin = tostring(origin),
            destination = tostring(destination),
            originName = CleanName(originName),
            destinationName = CleanName(destinationName),
            samples = {},
            sampleCount = 0
        }

        FlightTimeDB.routes[key] = record
    end

    record.originName = CleanName(originName or record.originName)
    record.destinationName = CleanName(destinationName or record.destinationName)
    record.continent = tonumber(continent) or record.continent
    record.mapID = nil

    distance = tonumber(distance)

    if distance and distance > 0 then
        record.distance = distance
        calibrationDirty = true
    end

    AddRouteSample(record, duration)
end

-- Best known single-flight duration between two nodes (no estimation).
local function DirectDuration(origin, destination)
    local personal = GetPersonalRoute(origin, destination)

    if personal and tonumber(personal.duration) then
        return tonumber(personal.duration)
    end

    local community = GetCommunityRoute(origin, destination)

    if community and tonumber(community.duration) then
        return tonumber(community.duration)
    end

    return nil
end

--------------------------------------------------
-- TAXI NODE HELPERS
--------------------------------------------------

local function GetTaxiNodeCount()
    return tonumber(Safe(NumTaxiNodes)) or 0
end

local function GetTaxiNodeName(index)
    local name = Safe(TaxiNodeName, index)

    if name then
        return name
    end

    return "Flight node " .. tostring(index)
end

-- The node type reported by the client: CURRENT, REACHABLE, DISTANT...
local function GetTaxiNodeType(index)
    local nodeType = Safe(TaxiNodeGetType, index)

    if nodeType then
        return string.upper(tostring(nodeType))
    end

    return nil
end

local function GetTaxiNodePosition(index)
    local x, y = Safe(TaxiNodePosition, index)

    if type(x) == "number" and type(y) == "number" then
        return x, y
    end

    return nil, nil
end

local function GetTaxiNodeID(index, name)
    if TaxiNodeGetNodeID then
        local id = Safe(TaxiNodeGetNodeID, index)

        if id then
            return tostring(id)
        end
    end

    -- Stable fallback: continent plus node name. Never the temporary
    -- taxi button index, and never the player's current zone map.
    return "c" .. tostring(cacheContinent) .. ":" ..
        string.lower(CleanName(name))
end

-- Converts parked pre-1.3 personal routes once both of their nodes are
-- visible on the taxi map currently open.
local function MigrateLegacyRoutes()
    local legacy = FlightTimeDB.legacyRoutes

    if type(legacy) ~= "table" then
        return
    end

    local migrated = 0

    for key, record in pairs(legacy) do
        local originName
        local destinationName

        if type(record) == "table" then
            originName = string.match(tostring(record.origin), "^%d+:(.+)$")
            destinationName = string.match(tostring(record.destination), "^%d+:(.+)$")
        end

        local originNode = originName and nodeByName[originName]
        local destinationNode = destinationName and nodeByName[destinationName]

        if originNode and destinationNode and originNode ~= destinationNode then
            local newKey = RouteKey(originNode.id, destinationNode.id)

            if not FlightTimeDB.routes[newKey] then
                record.origin = originNode.id
                record.destination = destinationNode.id
                record.continent = cacheContinent
                record.mapID = nil
                FlightTimeDB.routes[newKey] = record
                migrated = migrated + 1
            end

            legacy[key] = nil
        end
    end

    if next(legacy) == nil then
        FlightTimeDB.legacyRoutes = nil
    end

    if migrated > 0 then
        calibrationDirty = true
        Print("Converted " .. migrated .. " older route record(s) to the new format.")
    end
end

-- Rebuilds the node cache in place, reusing its tables.
local function BuildTaxiNodeCache()
    cacheContinent = GetContinentID()

    wipe(nodeByID)
    wipe(nodeByName)

    local count = GetTaxiNodeCount()

    for i = 1, count do
        local node = nodeCache[i]

        if not node then
            node = {}
            nodeCache[i] = node
        end

        local name = GetTaxiNodeName(i)

        node.name = name
        node.id = GetTaxiNodeID(i, name)
        node.x, node.y = GetTaxiNodePosition(i)

        nodeByID[node.id] = node
        nodeByName[string.lower(CleanName(name))] = node
    end

    for i = count + 1, nodeCount do
        nodeCache[i] = nil
    end

    nodeCount = count

    MigrateLegacyRoutes()
end

local function FindNodeAt(x, y)
    local best
    local bestDistance

    for i = 1, nodeCount do
        local node = nodeCache[i]

        if node.x and node.y then
            local dx = node.x - x
            local dy = node.y - y
            local distance = dx * dx + dy * dy

            if not bestDistance or distance < bestDistance then
                bestDistance = distance
                best = node
            end
        end
    end

    if best and bestDistance <= PATH_MATCH_SQ then
        return best
    end

    return nil
end

local function ClearPath()
    path.n = 0
    path.len = nil
    path.dest = nil
    path.idsOK = false
end

-- Reads the hop-by-hop route to the destination at `index` from the open
-- taxi map. Fills `path` with total length and (when resolvable) the
-- node IDs of every leg.
local function ResolvePath(index)
    ClearPath()

    local node = nodeCache[index]

    if not node or not GetNumRoutes then
        return
    end

    local hops = tonumber(Safe(GetNumRoutes, index)) or 0

    if hops < 1 or hops > MAX_HOPS then
        return
    end

    local length = 0
    local idsOK = true

    for h = 1, hops do
        local sx = Safe(TaxiGetSrcX, index, h)
        local sy = Safe(TaxiGetSrcY, index, h)
        local dx = Safe(TaxiGetDestX, index, h)
        local dy = Safe(TaxiGetDestY, index, h)

        if type(sx) ~= "number" or type(sy) ~= "number" or
            type(dx) ~= "number" or type(dy) ~= "number" then
            ClearPath()
            return
        end

        local ex = dx - sx
        local ey = dy - sy
        length = length + math.sqrt(ex * ex + ey * ey)

        local a = FindNodeAt(sx, sy)
        local b = FindNodeAt(dx, dy)

        if a and b then
            path.src[h] = a.id
            path.dst[h] = b.id
        else
            idsOK = false
        end
    end

    path.n = hops
    path.len = length
    path.dest = node.id
    path.idsOK = idsOK
end

local function StraightDistance(originID, destinationID)
    local a = nodeByID[originID]
    local b = nodeByID[destinationID]

    if not a or not b or not a.x or not a.y or not b.x or not b.y then
        return nil
    end

    local dx = b.x - a.x
    local dy = b.y - a.y
    local distance = math.sqrt(dx * dx + dy * dy)

    if distance <= 0 then
        return nil
    end

    return distance
end

--------------------------------------------------
-- ESTIMATION
--------------------------------------------------

-- Per-continent seconds-per-map-unit, taken as the median of your own
-- recorded (duration / distance) ratios.
local function RebuildCalibration()
    wipe(calibration)

    local buckets = {}

    for _, record in pairs(FlightTimeDB.routes) do
        if type(record) == "table" then
            local distance = tonumber(record.distance)
            local duration = tonumber(record.duration)
            local continent = tonumber(record.continent)

            if distance and distance > 0 and duration and continent then
                local list = buckets[continent]

                if not list then
                    list = {}
                    buckets[continent] = list
                end

                list[#list + 1] = duration / distance
            end
        end
    end

    for continent, list in pairs(buckets) do
        calibration[continent] = {
            value = CalculateMedian(list, #list),
            n = #list
        }
    end

    calibrationDirty = false
end

local function GetSecondsPerUnit(continent)
    if calibrationDirty then
        RebuildCalibration()
    end

    local entry = calibration[tonumber(continent)]

    if entry and entry.value and entry.n >= CALIBRATION_MIN_ROUTES then
        return entry.value, true
    end

    return DEFAULT_SECONDS_PER_MAP_UNIT * ESTIMATE_MULTIPLIER, false
end

-- Returns duration, source, count, low, high.
-- Sources: Personal, Community, Legs, Calibrated, Estimated.
local function GetRouteDuration(origin, destination, continent)
    if not origin or not destination then
        return nil, "No departure"
    end

    local personal = GetPersonalRoute(origin, destination)

    if personal and tonumber(personal.duration) then
        local n, low, high = SampleStats(personal.samples)
        return tonumber(personal.duration), "Personal", n, low, high
    end

    local community = GetCommunityRoute(origin, destination)

    if community and tonumber(community.duration) then
        return tonumber(community.duration), "Community",
            tonumber(community.sampleCount) or 1
    end

    local pathMatches = path.dest == destination and path.n > 0

    -- Sum of known individual legs along the actual route.
    if pathMatches and path.n > 1 and path.idsOK then
        local total = 0
        local complete = true

        for h = 1, path.n do
            local leg = DirectDuration(path.src[h], path.dst[h])

            if leg then
                total = total + leg
            else
                complete = false
                break
            end
        end

        if complete then
            return total, "Legs", path.n
        end
    end

    local distance

    if pathMatches and path.len and path.len > 0 then
        distance = path.len
    end

    if not distance and personal then
        distance = tonumber(personal.distance)
    end

    if not distance and community then
        distance = tonumber(community.distance)
    end

    if not distance then
        distance = StraightDistance(origin, destination)
    end

    if distance and distance > 0 then
        local perUnit, calibrated = GetSecondsPerUnit(continent)

        return math.max(MIN_ESTIMATE, distance * perUnit),
            calibrated and "Calibrated" or "Estimated"
    end

    return nil, "No data yet"
end

--------------------------------------------------
-- TIMER WINDOW
--------------------------------------------------

local function ApplyBackdrop(frame, r, g, b, a)
    if not frame.SetBackdrop then
        return
    end

    frame:SetBackdrop({
        bgFile = "Interface\\Tooltips\\UI-Tooltip-Background",
        edgeFile = "Interface\\Tooltips\\UI-Tooltip-Border",
        tile = true,
        tileSize = 16,
        edgeSize = 16,
        insets = { left = 4, right = 4, top = 4, bottom = 4 }
    })

    frame:SetBackdropColor(r, g, b, a)
end

local function ApplyTimerPosition()
    if not timerFrame then
        return
    end

    timerFrame:ClearAllPoints()

    local position = FlightTimeDB.settings.timerPosition

    if type(position) == "table" then
        timerFrame:SetPoint(
            position[1] or "CENTER",
            UIParent,
            position[2] or "CENTER",
            tonumber(position[3]) or 0,
            tonumber(position[4]) or -120
        )
    else
        timerFrame:SetPoint("CENTER", UIParent, "CENTER", 0, -120)
    end
end

local function ApplyTimerSettings()
    if not timerFrame then
        return
    end

    local s = FlightTimeDB.settings

    timerFrame:SetScale(Clamp(s.timerScale, 0.6, 1.6, 1))
    timerFrame:SetAlpha(Clamp(s.timerAlpha, 0.3, 1, 1))

    -- A locked timer does not capture the mouse, so it never blocks clicks.
    timerFrame:EnableMouse(previewMode or not s.timerLocked)
end

local function AlertLanding(seconds)
    Print(string.format("Landing in about %d seconds.", math.floor(seconds + 0.5)))

    if PlaySound then
        pcall(PlaySound, (SOUNDKIT and SOUNDKIT.READY_CHECK) or "ReadyCheck")
    end
end

--------------------------------------------------
-- ARRIVAL ANNOUNCEMENT
--------------------------------------------------

local ANNOUNCE_ORDER = { "AUTO", "PARTY", "RAID", "GUILD" }
local ANNOUNCE_LABELS = {
    AUTO = "Auto",
    PARTY = "Party",
    RAID = "Raid",
    GUILD = "Guild"
}

local function NormalizeAnnounceChoice(choice)
    choice = string.upper(tostring(choice or "AUTO"))

    if ANNOUNCE_LABELS[choice] then
        return choice
    end

    return "AUTO"
end

-- Returns the chat channel to use for the selected choice, or nil if the
-- player is not in the matching group or guild.
local function GetAnnounceChannel()
    local choice = NormalizeAnnounceChoice(FlightTimeDB.settings.announceChannel)

    if choice == "GUILD" then
        if IsInGuild and IsInGuild() then
            return "GUILD"
        end

        return nil
    end

    local inRaid = IsInRaid and IsInRaid()
    local inParty = IsInGroup and IsInGroup()

    if not inRaid and not inParty then
        return nil
    end

    if IsInGroup and LE_PARTY_CATEGORY_INSTANCE and
        IsInGroup(LE_PARTY_CATEGORY_INSTANCE) then
        return "INSTANCE_CHAT"
    end

    if choice == "RAID" then
        return inRaid and "RAID" or nil
    end

    if choice == "PARTY" then
        return "PARTY"
    end

    return inRaid and "RAID" or "PARTY"
end

local function UpdateAnnounceButton()
    if timerFrame and timerFrame.announce then
        local choice = NormalizeAnnounceChoice(FlightTimeDB.settings.announceChannel)
        timerFrame.announce:SetText("Tell: " .. ANNOUNCE_LABELS[choice])
    end
end

local function SetAnnounceChoice(choice)
    FlightTimeDB.settings.announceChannel = NormalizeAnnounceChoice(choice)
    UpdateAnnounceButton()
end

local function CycleAnnounceChoice()
    local current = NormalizeAnnounceChoice(FlightTimeDB.settings.announceChannel)

    for i = 1, #ANNOUNCE_ORDER do
        if ANNOUNCE_ORDER[i] == current then
            SetAnnounceChoice(ANNOUNCE_ORDER[i % #ANNOUNCE_ORDER + 1])
            break
        end
    end

    Print("Arrival messages go to: " ..
        ANNOUNCE_LABELS[NormalizeAnnounceChoice(FlightTimeDB.settings.announceChannel)] .. ".")
end

local function AnnounceArrival()
    if not flight.start then
        Print("You are not on a flight.")
        return
    end

    local now = GetNow()

    if lastAnnounce and now - lastAnnounce < ANNOUNCE_COOLDOWN then
        return
    end

    local channel = GetAnnounceChannel()

    if not channel then
        Print("Nobody to tell: you are not in the selected party, raid, or guild.")
        return
    end

    local text = "[FlightTime] "

    if flight.tracked and flight.destName then
        text = text .. "Flying to " .. flight.destName .. " - "
    else
        text = text .. "Flying - "
    end

    if flight.estimate then
        local remaining = flight.estimate - (now - flight.start)

        if remaining <= 3 then
            text = text .. "landing any moment now."
        else
            text = text .. "arriving in about " .. FormatTime(remaining) .. "."
        end
    else
        text = text .. "arrival time unknown (still learning this route)."
    end

    if pcall(SendChatMessage, text, channel) then
        lastAnnounce = now
    else
        Print("Could not send the message to " .. channel .. ".")
    end
end

local function CreateTimer()
    if timerFrame then
        return
    end

    local frame = CreateFrame("Frame", "FlightTimeTimerFrame", UIParent, BACKDROP_TEMPLATE)
    timerFrame = frame

    frame:SetWidth(272)
    frame:SetHeight(120)
    frame:SetFrameStrata("MEDIUM")
    frame:SetMovable(true)
    frame:RegisterForDrag("LeftButton")

    if frame.SetClampedToScreen then
        frame:SetClampedToScreen(true)
    end

    ApplyBackdrop(frame, 0.02, 0.04, 0.08, 0.92)

    frame.title = frame:CreateFontString(nil, "OVERLAY", "GameFontNormal")
    frame.title:SetPoint("TOPLEFT", frame, "TOPLEFT", 12, -9)
    frame.title:SetText("|cff66ccffFlightTime|r  |cff66ff66IN FLIGHT|r")

    frame.route = frame:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
    frame.route:SetPoint("TOPLEFT", frame.title, "BOTTOMLEFT", 0, -5)
    frame.route:SetWidth(248)
    frame.route:SetJustifyH("LEFT")

    if frame.route.SetWordWrap then
        frame.route:SetWordWrap(false)
    end

    frame.elapsed = frame:CreateFontString(nil, "OVERLAY", "GameFontNormalLarge")
    frame.elapsed:SetPoint("TOPLEFT", frame.route, "BOTTOMLEFT", 0, -7)

    frame.estimate = frame:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
    frame.estimate:SetPoint("TOPRIGHT", frame, "TOPRIGHT", -12, -50)

    frame.remaining = frame:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
    frame.remaining:SetPoint("TOPRIGHT", frame, "TOPRIGHT", -12, -66)

    frame.arrive = frame:CreateFontString(nil, "OVERLAY", "GameFontDisableSmall")
    frame.arrive:SetPoint("BOTTOMRIGHT", frame, "BOTTOMRIGHT", -12, 24)

    frame.bar = CreateFrame("StatusBar", nil, frame)
    frame.bar:SetPoint("BOTTOMLEFT", frame, "BOTTOMLEFT", 12, 12)
    frame.bar:SetWidth(248)
    frame.bar:SetHeight(8)
    frame.bar:SetMinMaxValues(0, 1)
    frame.bar:SetValue(0)
    frame.bar:SetStatusBarTexture("Interface\\TargetingFrame\\UI-StatusBar")
    frame.bar:SetStatusBarColor(0.2, 0.7, 1)

    local barBackground = frame.bar:CreateTexture(nil, "BACKGROUND")
    barBackground:SetAllPoints(frame.bar)

    if barBackground.SetColorTexture then
        barBackground:SetColorTexture(0.15, 0.15, 0.15, 0.9)
    else
        barBackground:SetTexture(0.15, 0.15, 0.15, 0.9)
    end

    -- Left-click: tell the group how long until arrival.
    -- Right-click: cycle the channel (Auto / Party / Raid / Guild).
    local announce = CreateFrame("Button", nil, frame, "UIPanelButtonTemplate")
    announce:SetWidth(92)
    announce:SetHeight(18)
    announce:SetPoint("TOPRIGHT", frame, "TOPRIGHT", -8, -7)
    announce:RegisterForClicks("LeftButtonUp", "RightButtonUp")

    announce:SetScript("OnClick", function(_, mouseButton)
        if mouseButton == "RightButton" then
            CycleAnnounceChoice()
        else
            AnnounceArrival()
        end
    end)

    announce:SetScript("OnEnter", function(self)
        GameTooltip:SetOwner(self, "ANCHOR_BOTTOM")
        GameTooltip:AddLine("Announce arrival time", 1, 1, 1)
        GameTooltip:AddLine("Left-click: send your ETA to the group", 0.8, 0.8, 0.8)
        GameTooltip:AddLine("Right-click: change channel", 0.8, 0.8, 0.8)
        GameTooltip:Show()
    end)

    announce:SetScript("OnLeave", function()
        GameTooltip:Hide()
    end)

    frame.announce = announce
    UpdateAnnounceButton()

    frame:SetScript("OnDragStart", function(self)
        if FlightTimeDB.settings.timerLocked and not previewMode then
            return
        end

        self:StartMoving()
    end)

    frame:SetScript("OnDragStop", function(self)
        self:StopMovingOrSizing()

        local point, _, relativePoint, x, y = self:GetPoint(1)
        local position = FlightTimeDB.settings.timerPosition

        if type(position) ~= "table" then
            position = {}
            FlightTimeDB.settings.timerPosition = position
        end

        position[1] = point
        position[2] = relativePoint
        position[3] = x
        position[4] = y
    end)

    frame:SetScript("OnUpdate", function(self, elapsed)
        if not flight.start then
            return
        end

        timerAccum = timerAccum + elapsed

        if timerAccum < TIMER_INTERVAL then
            return
        end

        timerAccum = 0

        local passed = GetNow() - flight.start
        local seconds = math.floor(passed)

        if seconds ~= lastElapsed then
            lastElapsed = seconds
            self.elapsed:SetText(FormatTime(seconds))
        end

        local estimate = flight.estimate

        if not estimate then
            return
        end

        local remaining = estimate - passed
        local remainingSeconds = math.floor(remaining)

        if remainingSeconds ~= lastRemaining then
            lastRemaining = remainingSeconds

            if remaining >= 0 then
                self.remaining:SetText("Left: " .. FormatTime(remaining))
            else
                self.remaining:SetText(
                    "|cffffaa44Over by " .. FormatTime(-remaining) .. "|r"
                )
            end
        end

        local over = remaining < 0

        if over ~= barOver then
            barOver = over

            if over then
                self.bar:SetStatusBarColor(1, 0.67, 0.27)
            else
                self.bar:SetStatusBarColor(0.2, 0.7, 1)
            end
        end

        self.bar:SetValue(math.min(1, passed / estimate))

        local alertSeconds = tonumber(FlightTimeDB.settings.alertSeconds) or 0

        if alertSeconds > 0 and not flight.alerted and
            remaining > 0 and remaining <= alertSeconds and
            estimate > alertSeconds * 1.5 then
            flight.alerted = true
            AlertLanding(remaining)
        end
    end)

    ApplyTimerPosition()
    ApplyTimerSettings()

    frame:Hide()
end

-- Sets the parts of the timer that do not change during a flight.
local function RefreshTimerStatic()
    local frame = timerFrame

    if not frame then
        return
    end

    lastElapsed = nil
    lastRemaining = nil
    barOver = nil
    timerAccum = TIMER_INTERVAL

    frame.bar:SetValue(0)
    frame.bar:SetStatusBarColor(0.2, 0.7, 1)
    frame.elapsed:SetText("0:00")

    if flight.tracked then
        frame.route:SetText(RouteLabel(flight.originName, flight.destName))
    else
        frame.route:SetText("Untracked flight")
    end

    if flight.estimate then
        frame.estimate:SetText(
            "Est: " .. FormatTime(flight.estimate) ..
            " (" .. tostring(flight.source or "?") .. ")"
        )
        frame.remaining:SetText("Left: " .. FormatTime(flight.estimate))
        frame.arrive:SetText(
            "Arrives ~" .. date("%I:%M %p", time() + flight.estimate)
        )
    else
        frame.estimate:SetText("Est: learning")
        frame.remaining:SetText("Left: --")
        frame.arrive:SetText("")
    end
end

-- Shows the timer with sample data so it can be positioned on the ground.
local function SetPreview(enabled)
    previewMode = enabled and true or false

    if not timerFrame then
        return
    end

    ApplyTimerSettings()

    if flight.start then
        return
    end

    if previewMode then
        timerFrame.route:SetText("Preview - drag to move, /ft test to close")
        timerFrame.elapsed:SetText("1:10")
        timerFrame.estimate:SetText("Est: 2:30 (Personal)")
        timerFrame.remaining:SetText("Left: 1:20")
        timerFrame.arrive:SetText("Arrives ~" .. date("%I:%M %p", time() + 80))
        timerFrame.bar:SetStatusBarColor(0.2, 0.7, 1)
        timerFrame.bar:SetValue(0.47)
        timerFrame:Show()
    else
        timerFrame:Hide()
    end
end

--------------------------------------------------
-- FLIGHT TRACKING
--------------------------------------------------

local function IsOnTaxi()
    return Safe(UnitOnTaxi, "player") and true or false
end

local function StartFlight()
    if flight.start then
        return
    end

    local now = GetNow()

    wipe(flight)
    flight.start = now

    -- Only flights that follow a real taxi selection are recorded. Scripted
    -- quest flights and flights already in progress at login are shown but
    -- not counted.
    if sel.time and sel.dest and sel.origin and (now - sel.time) <= SELECT_WINDOW then
        flight.tracked = true
        flight.origin = sel.origin
        flight.originName = sel.originName
        flight.dest = sel.dest
        flight.destName = sel.destName
        flight.continent = sel.continent
        flight.distance = sel.distance
        flight.estimate = sel.estimate
        flight.source = sel.source
    end

    wipe(sel)
    monitorFrame:Show()

    if timerFrame then
        RefreshTimerStatic()

        if timerEnabled or previewMode then
            timerFrame:Show()
        end
    end
end

local function FinishFlight(completed, endTime)
    if not flight.start then
        return
    end

    local duration = (endTime or GetNow()) - flight.start
    local stats = GetCharacterStats()

    if flight.tracked and stats then
        if completed and duration >= MIN_FLIGHT_TIME and duration <= MAX_FLIGHT_TIME then
            stats.totalSeconds = stats.totalSeconds + duration
            stats.completedFlights = stats.completedFlights + 1
            stats.longestFlight = math.max(stats.longestFlight, duration)
            session.seconds = session.seconds + duration
            session.flights = session.flights + 1

            local message = "Flight recorded: " ..
                RouteLabel(flight.originName, flight.destName) ..
                " - " .. FormatTime(duration)

            if flight.estimate then
                message = message .. " (estimated " ..
                    FormatTime(flight.estimate) .. ")"
            end

            SaveRoute(
                flight.origin,
                flight.dest,
                flight.originName,
                flight.destName,
                duration,
                flight.continent,
                flight.distance
            )

            Print(message)
        else
            stats.interruptedFlights = stats.interruptedFlights + 1
        end
    else
        Debug("Untracked flight ended after " .. FormatTime(duration) .. ".")
    end

    wipe(flight)
    monitorFrame:Hide()

    if timerFrame and not previewMode then
        timerFrame:Hide()
    end
end

-- Polls the taxi state, but only while a selection is pending or a flight
-- is active (the frame is hidden the rest of the time).
local monitorElapsed = 0

monitorFrame:SetScript("OnUpdate", function(self, elapsed)
    monitorElapsed = monitorElapsed + elapsed

    if monitorElapsed < MONITOR_INTERVAL then
        return
    end

    monitorElapsed = 0

    local now = GetNow()

    if flight.start then
        if IsOnTaxi() then
            flight.offSince = nil
        elseif not flight.offSince then
            flight.offSince = now
        elseif now - flight.offSince > END_GRACE then
            -- Use the moment the taxi ended, not the end of the grace period.
            FinishFlight(true, flight.offSince)
        end
    elseif IsOnTaxi() then
        StartFlight()
    elseif sel.time and now - sel.time > SELECT_WINDOW then
        wipe(sel)
        self:Hide()
    end
end)

--------------------------------------------------
-- TAXI ORIGIN / DESTINATION CAPTURE
--------------------------------------------------

-- Identifies the departure node from the client's own CURRENT marker.
-- No coordinate guessing: if it is not found, the flight is not recorded.
local function CaptureOrigin()
    BuildTaxiNodeCache()

    pendingOrigin = nil
    pendingOriginName = nil

    for i = 1, nodeCount do
        if GetTaxiNodeType(i) == "CURRENT" then
            pendingOrigin = nodeCache[i].id
            pendingOriginName = nodeCache[i].name
            Debug("Departure identified: " .. tostring(pendingOriginName))
            return
        end
    end

    Debug("Could not identify the departure flight master; this flight will not be recorded.")
end

local function SetDestination(index)
    local node = nodeCache[index]

    if not node then
        return
    end

    ResolvePath(index)

    sel.origin = pendingOrigin
    sel.originName = pendingOriginName
    sel.dest = node.id
    sel.destName = node.name
    sel.continent = cacheContinent
    sel.time = GetNow()

    if path.dest == node.id and path.len and path.len > 0 then
        sel.distance = path.len
    elseif pendingOrigin then
        sel.distance = StraightDistance(pendingOrigin, node.id)
    else
        sel.distance = nil
    end

    sel.estimate, sel.source = GetRouteDuration(pendingOrigin, node.id, cacheContinent)

    monitorFrame:Show()
end

local function HookTaxiSelection()
    if taxiSelectionHooked then
        return
    end

    if hooksecurefunc and TakeTaxiNode then
        local ok = pcall(hooksecurefunc, "TakeTaxiNode", SetDestination)

        if ok then
            taxiSelectionHooked = true
        end
    end
end

--------------------------------------------------
-- FLIGHT MASTER TOOLTIP
--------------------------------------------------

local function AddFlightTooltip(tooltip, index)
    if not tooltip or not index then
        return
    end

    local node = nodeCache[index]

    if not node then
        return
    end

    if GetTaxiNodeType(index) == "CURRENT" or
        (pendingOrigin and node.id == pendingOrigin) then
        tooltip:AddLine("FlightTime: Current location", 0.4, 1.0, 0.4)
        tooltip:Show()
        return
    end

    if not pendingOrigin then
        tooltip:AddLine(
            "FlightTime: departure unknown (flight will not be recorded)",
            0.65, 0.65, 0.65
        )
        tooltip:Show()
        return
    end

    ResolvePath(index)

    local duration, source, n, low, high =
        GetRouteDuration(pendingOrigin, node.id, cacheContinent)

    if duration then
        local exact = source == "Personal" or source == "Community"
        local text = "FlightTime: " .. (exact and "" or "~") ..
            FormatTime(duration) .. " (" .. source

        if n and n > 0 then
            if source == "Personal" then
                text = text .. ", " .. n .. (n == 1 and " sample" or " samples")
            elseif source == "Community" then
                text = text .. ", " .. n .. (n == 1 and " report" or " reports")
            elseif source == "Legs" then
                text = text .. ", " .. n .. " legs"
            end
        end

        text = text .. ")"

        if exact then
            tooltip:AddLine(text, 0.4, 0.8, 1)
        else
            tooltip:AddLine(text, 0.7, 0.8, 0.9)
        end

        if low and high and high - low >= 1 then
            tooltip:AddLine(
                "  Range " .. FormatTime(low) .. " - " .. FormatTime(high),
                0.6, 0.6, 0.6
            )
        end
    else
        tooltip:AddLine("FlightTime: No route data yet", 0.65, 0.65, 0.65)
    end

    tooltip:Show()
end

local function HookTaxiTooltips()
    -- Hooks cannot be removed, so this must only ever run once.
    if tooltipHooked or not hooksecurefunc then
        return
    end

    if TaxiNodeOnButtonEnter then
        local ok = pcall(
            hooksecurefunc,
            "TaxiNodeOnButtonEnter",
            function(button)
                if button and button.GetID then
                    AddFlightTooltip(GameTooltip, button:GetID())
                end
            end
        )

        if ok then
            tooltipHooked = true
        end
    end
end

--------------------------------------------------
-- COMMUNITY SHARING
--------------------------------------------------

local function RegisterPrefix()
    if C_ChatInfo and C_ChatInfo.RegisterAddonMessagePrefix then
        pcall(C_ChatInfo.RegisterAddonMessagePrefix, PREFIX)
    elseif RegisterAddonMessagePrefix then
        pcall(RegisterAddonMessagePrefix, PREFIX)
    end
end

local function SendMessage(message, channel)
    if C_ChatInfo and C_ChatInfo.SendAddonMessage then
        C_ChatInfo.SendAddonMessage(PREFIX, message, channel)
    elseif SendAddonMessage then
        SendAddonMessage(PREFIX, message, channel)
    end
end

local function GetShareChannel()
    if IsInGuild and IsInGuild() then
        return "GUILD"
    end

    if IsInRaid and IsInRaid() then
        return "RAID"
    end

    if IsInGroup and IsInGroup() then
        return "PARTY"
    end

    return nil
end

local function RecomputeCommunity(record)
    wipe(valuesBuf)

    local n = 0

    for _, observation in pairs(record.observations) do
        local value = type(observation) == "table" and tonumber(observation.duration)

        if value then
            n = n + 1
            valuesBuf[n] = value
        end
    end

    record.sampleCount = n
    record.duration = CalculateMedian(valuesBuf, n)
end

-- Drops stale observations, empty records and rebuilds the counters that
-- cap how much data any one sender can add.
local function PruneCommunity()
    local now = time()

    wipe(senderCount)
    communityCount = 0

    for key, record in pairs(FlightTimeDB.community) do
        local keep = false

        if type(record) == "table" and type(record.observations) == "table" then
            local changed = false

            for sender, observation in pairs(record.observations) do
                if type(observation) ~= "table" then
                    record.observations[sender] = nil
                    changed = true
                else
                    if not tonumber(observation.got) then
                        observation.got = now
                    end

                    if now - observation.got > COMMUNITY_MAX_AGE then
                        record.observations[sender] = nil
                        changed = true
                    else
                        senderCount[sender] = (senderCount[sender] or 0) + 1
                    end
                end
            end

            if next(record.observations) then
                keep = true

                if changed then
                    RecomputeCommunity(record)
                end
            end
        end

        if keep then
            communityCount = communityCount + 1
        else
            FlightTimeDB.community[key] = nil
        end
    end
end

local function MergeCommunityRecord(
    sender,
    origin,
    destination,
    originName,
    destinationName,
    duration,
    updated
)
    duration = tonumber(duration)

    if not duration or duration < MIN_FLIGHT_TIME or duration > MAX_FLIGHT_TIME then
        return false
    end

    if not IsValidID(origin) or not IsValidID(destination) or origin == destination then
        return false
    end

    sender = CleanName(sender)

    local now = time()

    updated = tonumber(updated) or 0

    if updated > now + 86400 then
        updated = now
    end

    local key = RouteKey(origin, destination)

    -- Reject values that contradict well-established personal data.
    local personal = FlightTimeDB.routes[key]

    if personal and tonumber(personal.duration) and
        type(personal.samples) == "table" and #personal.samples >= 3 then
        local own = tonumber(personal.duration)

        if math.abs(duration - own) > own * PLAUSIBLE_DEVIATION then
            Debug("Ignored implausible report for " .. RouteLabel(originName, destinationName))
            return false
        end
    end

    local record = FlightTimeDB.community[key]
    local existing = type(record) == "table"
        and type(record.observations) == "table"
        and record.observations[sender]

    if not existing then
        if (senderCount[sender] or 0) >= COMMUNITY_MAX_PER_SENDER then
            return false
        end

        if type(record) ~= "table" and communityCount >= COMMUNITY_MAX_ROUTES then
            return false
        end
    end

    if type(record) ~= "table" then
        record = {
            origin = origin,
            destination = destination,
            originName = CleanName(originName),
            destinationName = CleanName(destinationName),
            observations = {}
        }

        FlightTimeDB.community[key] = record
        communityCount = communityCount + 1
    end

    if type(record.observations) ~= "table" then
        record.observations = {}
    end

    if existing then
        -- Never let an older report overwrite a newer one from the same sender.
        if updated > 0 and tonumber(existing.updated) and updated <= existing.updated then
            return false
        end
    else
        existing = {}
        record.observations[sender] = existing
        senderCount[sender] = (senderCount[sender] or 0) + 1
    end

    existing.duration = duration
    existing.updated = updated
    existing.got = now

    RecomputeCommunity(record)

    return true
end

local function AllowMessage(sender, now)
    local state = rateState[sender]

    if not state then
        state = { now, 0 }
        rateState[sender] = state
    end

    if now - state[1] > RATE_WINDOW then
        state[1] = now
        state[2] = 0
    end

    state[2] = state[2] + 1

    return state[2] <= RATE_MAX
end

local function HandleAddonMessage(prefix, message, channel, sender)
    if prefix ~= PREFIX or type(message) ~= "string" or
        #message > MAX_MESSAGE_LENGTH or type(sender) ~= "string" then
        return
    end

    if channel ~= "GUILD" and channel ~= "RAID" and channel ~= "PARTY" then
        return
    end

    -- Addon messages are echoed back to the sender; ignore our own.
    if string.match(sender, "^[^%-]+") == playerName then
        return
    end

    if not AllowMessage(sender, GetNow()) then
        return
    end

    local n = SplitFields(message, "|", fieldBuf, 9)

    if n == 8 and fieldBuf[1] == "R" and fieldBuf[2] == "1" then
        MergeCommunityRecord(
            sender,
            fieldBuf[3],
            fieldBuf[4],
            fieldBuf[5],
            fieldBuf[6],
            fieldBuf[7],
            fieldBuf[8]
        )
    end
end

-- Records are sent one at a time from a timer instead of in a burst, so
-- the server's addon-message throttle never drops or disconnects us.
local function ShareRecords()
    if sendHead <= sendCount then
        Print("Already sharing records.")
        return
    end

    local now = GetNow()

    if lastSync and now - lastSync < SYNC_COOLDOWN then
        Print("Please wait " .. math.ceil(SYNC_COOLDOWN - (now - lastSync)) ..
            " seconds before syncing again.")
        return
    end

    local channel = GetShareChannel()

    if not channel then
        Print("You must be in a guild, party, or raid to share records.")
        return
    end

    wipe(sendQueue)
    sendHead = 1
    sendCount = 0
    sendSent = 0

    for key, record in pairs(FlightTimeDB.routes) do
        if type(record) == "table" and tonumber(record.duration) then
            sendCount = sendCount + 1
            sendQueue[sendCount] = key
        end
    end

    if sendCount == 0 then
        Print("No route records to share yet.")
        return
    end

    lastSync = now
    sendAccum = SEND_INTERVAL
    senderFrame:Show()

    Print("Sharing " .. sendCount .. " route record(s) with " .. channel .. "...")
end

senderFrame:SetScript("OnUpdate", function(self, elapsed)
    sendAccum = sendAccum + elapsed

    if sendAccum < SEND_INTERVAL then
        return
    end

    sendAccum = 0

    if sendHead > sendCount then
        wipe(sendQueue)
        sendHead = 1
        sendCount = 0
        self:Hide()
        Print("Shared " .. sendSent .. " route record(s).")
        return
    end

    local channel = GetShareChannel()

    if not channel then
        wipe(sendQueue)
        sendHead = 1
        sendCount = 0
        self:Hide()
        Print("Sharing stopped: no longer in a guild, party, or raid.")
        return
    end

    local key = sendQueue[sendHead]
    sendHead = sendHead + 1

    local record = FlightTimeDB.routes[key]

    if type(record) == "table" and tonumber(record.duration) then
        local message = "R|1|" .. tostring(record.origin) ..
            "|" .. tostring(record.destination) ..
            "|" .. CleanName(record.originName) ..
            "|" .. CleanName(record.destinationName) ..
            "|" .. math.floor(record.duration) ..
            "|" .. tostring(math.floor(tonumber(record.updated) or 0))

        if #message <= MAX_MESSAGE_LENGTH then
            SendMessage(message, channel)
            sendSent = sendSent + 1
        end
    end
end)

--------------------------------------------------
-- MANUAL EXPORT / IMPORT
--------------------------------------------------

-- Export format (chat-safe, no "|"):
--   FT2~origin~destination~originName~destinationName~seconds~timestamp
-- The older FT1| format is still accepted on import.
local function ImportRecord(line)
    if type(line) ~= "string" then
        return false
    end

    line = string.match(line, "^%s*(.-)%s*$")

    local sep

    if string.sub(line, 1, 4) == "FT2~" then
        sep = "~"
    elseif string.sub(line, 1, 4) == "FT1|" then
        sep = "|"
    else
        return false
    end

    if SplitFields(line, sep, fieldBuf, 8) ~= 7 then
        return false
    end

    return MergeCommunityRecord(
        "manual-import",
        fieldBuf[2],
        fieldBuf[3],
        fieldBuf[4],
        fieldBuf[5],
        fieldBuf[6],
        fieldBuf[7]
    )
end

local function CreateDataWindow()
    if dataFrame then
        return
    end

    local f = CreateFrame("Frame", "FlightTimeDataFrame", UIParent, BACKDROP_TEMPLATE)
    dataFrame = f

    f:SetWidth(440)
    f:SetHeight(320)
    f:SetPoint("CENTER", UIParent, "CENTER", 0, 40)
    f:SetFrameStrata("DIALOG")
    f:SetMovable(true)
    f:EnableMouse(true)
    f:RegisterForDrag("LeftButton")
    f:SetClampedToScreen(true)

    ApplyBackdrop(f, 0.02, 0.04, 0.08, 0.96)

    f:SetScript("OnDragStart", function(self)
        self:StartMoving()
    end)

    f:SetScript("OnDragStop", function(self)
        self:StopMovingOrSizing()
    end)

    f.title = f:CreateFontString(nil, "OVERLAY", "GameFontNormal")
    f.title:SetPoint("TOPLEFT", f, "TOPLEFT", 14, -12)

    f.hint = f:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
    f.hint:SetPoint("BOTTOMLEFT", f, "BOTTOMLEFT", 14, 18)

    local close = CreateFrame("Button", nil, f, "UIPanelCloseButton")
    close:SetPoint("TOPRIGHT", f, "TOPRIGHT", -2, -2)

    local scroll = CreateFrame(
        "ScrollFrame",
        "FlightTimeDataScroll",
        f,
        "UIPanelScrollFrameTemplate"
    )
    scroll:SetPoint("TOPLEFT", f, "TOPLEFT", 14, -34)
    scroll:SetPoint("BOTTOMRIGHT", f, "BOTTOMRIGHT", -34, 46)

    local edit = CreateFrame("EditBox", nil, scroll)
    edit:SetMultiLine(true)
    edit:SetAutoFocus(false)
    edit:SetFontObject(ChatFontNormal or GameFontHighlight)
    edit:SetWidth(380)
    edit:SetHeight(220)
    edit:SetMaxLetters(0)

    edit:SetScript("OnEscapePressed", function(self)
        self:ClearFocus()
    end)

    edit:SetScript("OnTextChanged", function(self)
        local _, lines = string.gsub(self:GetText() or "", "\n", "\n")
        self:SetHeight(math.max(220, (lines + 1) * 14))
    end)

    scroll:SetScrollChild(edit)
    f.edit = edit

    local button = CreateFrame("Button", nil, f, "UIPanelButtonTemplate")
    button:SetWidth(100)
    button:SetHeight(22)
    button:SetPoint("BOTTOMRIGHT", f, "BOTTOMRIGHT", -16, 14)
    button:SetText("Import")

    button:SetScript("OnClick", function()
        local good = 0
        local bad = 0

        for line in string.gmatch(edit:GetText() or "", "[^\r\n]+") do
            if string.find(line, "%S") then
                if ImportRecord(line) then
                    good = good + 1
                else
                    bad = bad + 1
                end
            end
        end

        Print("Imported " .. good .. " record(s); skipped " .. bad .. ".")
    end)

    f.importButton = button

    if UISpecialFrames then
        table.insert(UISpecialFrames, "FlightTimeDataFrame")
    end

    f:Hide()
end

local function ShowDataWindow(mode, text)
    CreateDataWindow()

    local f = dataFrame

    f.edit:SetText(text or "")

    if mode == "import" then
        f.title:SetText("FlightTime import")
        f.hint:SetText("Paste FT2~ lines, then click Import.")
        f.importButton:Show()
    else
        f.title:SetText("FlightTime export")
        f.hint:SetText("Press Ctrl+C to copy, then close.")
        f.importButton:Hide()
    end

    f:Show()
    f.edit:SetFocus()

    if mode == "export" then
        f.edit:HighlightText()
    end
end

local function ExportRecords()
    local lines = {}
    local count = 0

    for _, record in pairs(FlightTimeDB.routes) do
        if type(record) == "table" and tonumber(record.duration) then
            count = count + 1
            lines[count] = table.concat({
                "FT2",
                tostring(record.origin),
                tostring(record.destination),
                CleanName(record.originName),
                CleanName(record.destinationName),
                tostring(math.floor(record.duration)),
                tostring(math.floor(tonumber(record.updated) or 0))
            }, "~")
        end
    end

    table.sort(lines)

    ShowDataWindow("export", table.concat(lines, "\n"))
    Print("Exported " .. count .. " route record(s).")
end

--------------------------------------------------
-- COMMANDS
--------------------------------------------------

local function ShowPlaytime()
    local stats = GetCharacterStats()

    if not stats then
        return
    end

    Print("Character: " .. playerName .. " - " .. playerRealm)

    Print(
        "Total flight time: " ..
        FormatTime(stats.totalSeconds) ..
        " across " .. stats.completedFlights .. " completed flight(s)."
    )

    Print("Longest flight: " .. FormatTime(stats.longestFlight))

    Print(
        "This session: " ..
        FormatTime(session.seconds) ..
        " across " .. session.flights .. " flight(s)."
    )

    Print("Interrupted flights: " .. stats.interruptedFlights)
end

local function ShowDatabaseStats()
    local personal = 0
    local legacy = 0

    for _ in pairs(FlightTimeDB.routes) do
        personal = personal + 1
    end

    if type(FlightTimeDB.legacyRoutes) == "table" then
        for _ in pairs(FlightTimeDB.legacyRoutes) do
            legacy = legacy + 1
        end
    end

    Print("Personal routes: " .. personal)
    Print("Community routes: " .. communityCount)

    if legacy > 0 then
        Print(legacy .. " older route(s) waiting to be converted (open that continent's flight map).")
    end

    if calibrationDirty then
        RebuildCalibration()
    end

    local any = false

    for continent, entry in pairs(calibration) do
        any = true
        Print(string.format(
            "Calibration (continent %d): %.0f s/unit from %d route(s)%s",
            continent,
            entry.value or 0,
            entry.n,
            entry.n >= CALIBRATION_MIN_ROUTES and "" or " (need " ..
                CALIBRATION_MIN_ROUTES .. " to use)"
        ))
    end

    if not any then
        Print("Calibration: no distance data yet; using the default estimate.")
    end
end

-- Lists personal routes whose names contain `filter` (case-insensitive).
local function ShowRoutes(filter)
    local needle = string.lower(filter or "")
    local items = {}

    for _, record in pairs(FlightTimeDB.routes) do
        if type(record) == "table" and tonumber(record.duration) then
            local label = RouteLabel(record.originName, record.destinationName)

            if needle == "" or string.find(string.lower(label), needle, 1, true) then
                items[#items + 1] = {
                    label = label,
                    sort = string.lower(label),
                    duration = record.duration,
                    samples = SampleStats(record.samples)
                }
            end
        end
    end

    if #items == 0 then
        Print("No matching personal routes.")
        return
    end

    table.sort(items, function(a, b)
        return a.sort < b.sort
    end)

    local limit = math.min(#items, 25)

    for i = 1, limit do
        local item = items[i]
        Print(item.label .. ": " .. FormatTime(item.duration) ..
            " (" .. item.samples .. (item.samples == 1 and " sample)" or " samples)"))
    end

    if #items > limit then
        Print((#items - limit) .. " more. Add text to filter, e.g. /ft routes ironforge")
    end
end

local function ForgetRoute(text)
    if text == "" then
        Print("Usage: /ft forget <part of a route name, or the full \"A -> B\" label>")
        return
    end

    local needle = string.lower(text)
    local matches = {}
    local count = 0
    local exactKey

    for key, record in pairs(FlightTimeDB.routes) do
        if type(record) == "table" then
            local label = string.lower(
                RouteLabel(record.originName, record.destinationName)
            )

            if label == needle then
                exactKey = key
            end

            if string.find(label, needle, 1, true) then
                count = count + 1
                matches[count] = key
            end
        end
    end

    if exactKey then
        matches[1] = exactKey
        count = 1
    end

    if count == 0 then
        Print("No personal route matches \"" .. text .. "\".")
        return
    end

    if count > 1 then
        Print(count .. " routes match; be more specific:")

        for i = 1, math.min(count, 8) do
            local r = FlightTimeDB.routes[matches[i]]
            Print("  " .. RouteLabel(r.originName, r.destinationName))
        end

        return
    end

    local record = FlightTimeDB.routes[matches[1]]

    FlightTimeDB.routes[matches[1]] = nil
    calibrationDirty = true

    Print("Forgot " .. RouteLabel(record.originName, record.destinationName) .. ".")
end

local function ToggleTimer()
    timerEnabled = not timerEnabled
    FlightTimeDB.settings.timerEnabled = timerEnabled

    if timerFrame and not previewMode then
        if timerEnabled and flight.start then
            timerFrame:Show()
        else
            timerFrame:Hide()
        end
    end

    Print("In-flight timer " .. (timerEnabled and "enabled." or "disabled."))
end

local function SetTimerLocked(locked)
    FlightTimeDB.settings.timerLocked = locked
    ApplyTimerSettings()
    Print("Timer " .. (locked and "locked." or "unlocked. Use /ft test to show it and drag it."))
end

local function SetNumberSetting(name, argument, low, high, label)
    local value = tonumber(argument)

    if not value then
        Print("Usage: /ft " .. label .. " <" .. low .. " - " .. high .. ">")
        return
    end

    FlightTimeDB.settings[name] = Clamp(value, low, high, 1)
    ApplyTimerSettings()
    Print(label .. " set to " .. FlightTimeDB.settings[name] .. ".")
end

local function SetAlert(argument)
    local text = string.lower(argument or "")

    if text == "off" or text == "0" then
        FlightTimeDB.settings.alertSeconds = 0
        Print("Landing alert off.")
        return
    end

    local value = tonumber(text)

    if not value then
        Print("Usage: /ft alert <seconds before landing | off>")
        return
    end

    FlightTimeDB.settings.alertSeconds = Clamp(value, 1, 120, 10)
    Print("Landing alert at " .. FlightTimeDB.settings.alertSeconds .. " seconds.")
end

local function ResetData(what)
    if what == "session" then
        session.seconds = 0
        session.flights = 0
        Print("Session statistics reset.")
    elseif what == "position" then
        FlightTimeDB.settings.timerPosition = nil
        ApplyTimerPosition()
        Print("Timer position reset.")
    else
        Print("Usage: /ft reset session | position")
    end
end

local function ShowHelp()
    Print("FlightTime " .. VERSION)
    Print("/ft playtime - Character flight statistics")
    Print("/ft stats - Route database and calibration statistics")
    Print("/ft routes [text] - List your recorded routes")
    Print("/ft forget <text> - Delete one personal route")
    Print("/ft sync - Share records with guild/party/raid")
    Print("/ft export - Export personal route records")
    Print("/ft import [FT2~...] - Open the import window (or import one line)")
    Print("/ft timer - Toggle the in-flight timer")
    Print("/ft test - Show or hide a preview timer so you can drag it")
    Print("/ft lock | unlock - Lock or unlock timer dragging")
    Print("/ft scale <0.6-1.6> | alpha <0.3-1> - Timer appearance")
    Print("/ft alert <seconds|off> - Landing alert")
    Print("/ft tell [auto|party|raid|guild] - Send your ETA to the group, or set the channel")
    Print("/ft reset session | position")
    Print("/ft debug - Toggle diagnostic messages")
    Print("/ft purgebackup - Delete unconverted older route records")
end

local function SlashCommand(message)
    if not dbReady then
        return
    end

    local command, argument = string.match(
        message or "",
        "^%s*(%S*)%s*(.-)%s*$"
    )

    command = string.lower(command or "")
    argument = argument or ""

    if command == "playtime" then
        ShowPlaytime()
    elseif command == "stats" then
        ShowDatabaseStats()
    elseif command == "routes" then
        ShowRoutes(argument)
    elseif command == "forget" then
        ForgetRoute(argument)
    elseif command == "sync" then
        ShareRecords()
    elseif command == "export" then
        ExportRecords()
    elseif command == "import" then
        if argument == "" then
            ShowDataWindow("import", "")
        elseif ImportRecord(argument) then
            Print("Imported 1 record.")
        else
            Print("That line is not a valid FT2~ record.")
        end
    elseif command == "timer" then
        ToggleTimer()
    elseif command == "test" then
        SetPreview(not previewMode)
    elseif command == "lock" then
        SetTimerLocked(true)
    elseif command == "unlock" then
        SetTimerLocked(false)
    elseif command == "scale" then
        SetNumberSetting("timerScale", argument, 0.6, 1.6, "scale")
    elseif command == "alpha" then
        SetNumberSetting("timerAlpha", argument, 0.3, 1, "alpha")
    elseif command == "alert" then
        SetAlert(argument)
    elseif command == "tell" then
        if argument == "" then
            AnnounceArrival()
        else
            SetAnnounceChoice(argument)
            Print("Arrival messages go to: " ..
                ANNOUNCE_LABELS[NormalizeAnnounceChoice(argument)] .. ".")
        end
    elseif command == "reset" then
        ResetData(string.lower(argument))
    elseif command == "debug" then
        FlightTimeDB.settings.debug = not FlightTimeDB.settings.debug
        Print("Debug messages " .. (FlightTimeDB.settings.debug and "on." or "off."))
    elseif command == "purgebackup" then
        FlightTimeDB.legacyRoutes = nil
        Print("Deleted unconverted older route records.")
    else
        ShowHelp()
    end
end

SLASH_FLIGHTTIME1 = "/ft"
SLASH_FLIGHTTIME2 = "/flighttime"
SlashCmdList = SlashCmdList or {}
SlashCmdList["FLIGHTTIME"] = SlashCommand

--------------------------------------------------
-- EVENTS
--------------------------------------------------

local eventFrame = CreateFrame("Frame")

eventFrame:RegisterEvent("ADDON_LOADED")
eventFrame:RegisterEvent("PLAYER_LOGIN")
eventFrame:RegisterEvent("PLAYER_CONTROL_GAINED")
eventFrame:RegisterEvent("PLAYER_ENTERING_WORLD")
eventFrame:RegisterEvent("CHAT_MSG_ADDON")
eventFrame:RegisterEvent("TAXIMAP_OPENED")
eventFrame:RegisterEvent("PLAYER_LOGOUT")

eventFrame:SetScript("OnEvent", function(self, event, ...)
    if event == "ADDON_LOADED" then
        local name = ...

        if name == ADDON or name == "FlightTime" then
            InitializeDatabase()
            self:UnregisterEvent("ADDON_LOADED")
        end

    elseif event == "PLAYER_LOGIN" then
        InitializeDatabase()
        InitializeCharacter()
        PruneCommunity()
        RegisterPrefix()
        CreateTimer()
        HookTaxiTooltips()
        HookTaxiSelection()

        Print("v" .. VERSION .. " loaded. Type /ft for commands.")

    elseif not dbReady or not characterKey then
        -- Anything below needs the database and character to exist.
        return

    elseif event == "TAXIMAP_OPENED" then
        -- Capture the departure node and cache this map's node positions.
        CaptureOrigin()

        -- These hooks are guarded and are installed only once.
        HookTaxiTooltips()
        HookTaxiSelection()

    elseif event == "PLAYER_CONTROL_GAINED" then
        if flight.start and (GetNow() - flight.start) >= END_GRACE then
            FinishFlight(true, GetNow())
        end

    elseif event == "PLAYER_ENTERING_WORLD" then
        if flight.start then
            if not IsOnTaxi() then
                FinishFlight(false)
            end
        elseif IsOnTaxi() then
            -- /reload or login mid-flight: show the timer, record nothing.
            StartFlight()
        end

    elseif event == "CHAT_MSG_ADDON" then
        HandleAddonMessage(...)

    elseif event == "PLAYER_LOGOUT" then
        if flight.start and flight.tracked then
            local stats = GetCharacterStats()

            if stats then
                stats.interruptedFlights = stats.interruptedFlights + 1
            end

            wipe(flight)
        end
    end
end)
