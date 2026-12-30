-- Collect citation markers as data and let Pandoc serialize their targets.

local SOURCES = {}

local function without_utm_source(target)
  local resource, fragment = target:match("^(.-)(#.*)$")
  if not resource then resource, fragment = target, "" end

  local base, query = resource:match("^(.-)%?(.*)$")
  if not query then return target end

  local kept = {}
  for field in (query .. "&"):gmatch("(.-)&") do
    local key = field:match("^([^=]*)")
    if key ~= "utm_source" then kept[#kept + 1] = field end
  end

  if #kept == 0 then return base .. fragment end
  return base .. "?" .. table.concat(kept, "&") .. fragment
end

local function collect_source(el)
  local marker = pandoc.utils.stringify(el)
  if not marker:match("^%[%d+%]$") then return nil end

  local target = without_utm_source(el.target)
  if target:find("%c") then
    error("source target " .. marker .. " contains an ASCII control character")
  end
  SOURCES[#SOURCES + 1] = {
    marker = marker,
    target = target,
  }
  return pandoc.RawInline("asciidoc", marker)
end

local function source_item(markers, target)
  local inlines = pandoc.Inlines {}
  for index, marker in ipairs(markers) do
    if index > 1 then inlines:insert(pandoc.Space()) end
    inlines:insert(pandoc.Str(marker))
  end
  inlines:insert(pandoc.Space())
  inlines:insert(pandoc.Str(target))
  return { pandoc.Plain(inlines) }
end

local function append_sources(doc, heading_level)
  if #SOURCES == 0 then return doc end

  local groups_by_target, targets = {}, {}
  for _, source in ipairs(SOURCES) do
    local group = groups_by_target[source.target]
    if not group then
      group = { markers = {}, seen = {} }
      groups_by_target[source.target] = group
      targets[#targets + 1] = source.target
    end
    if not group.seen[source.marker] then
      group.markers[#group.markers + 1] = source.marker
      group.seen[source.marker] = true
    end
  end

  local items = {}
  for _, target in ipairs(targets) do
    items[#items + 1] = source_item(groups_by_target[target].markers, target)
  end
  doc.blocks:insert(pandoc.Header(heading_level, "Sources"))
  doc.blocks:insert(pandoc.Para(
    "Marker and target, recovered from the docx relationships."
  ))
  doc.blocks:insert(pandoc.BulletList(items))
  return doc
end
