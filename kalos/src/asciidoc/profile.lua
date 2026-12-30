-- Own heading transforms that otherwise vary with Pandoc's filter ordering.

local function shift_embedded_header(header)
  header.level = header.level + 1
  return header
end

local function shift_standalone_header(header)
  if header.level == 1 then return pandoc.Para(header.content) end
  header.level = header.level - 1
  return header
end

local function apply_asciidoc_profile(doc)
  local configured = doc.meta and doc.meta["kalos-asciidoc-profile"]
  if not configured then return doc, 2 end

  local profile = pandoc.utils.stringify(configured)
  if profile == "embedded" then
    return doc:walk { Header = shift_embedded_header }, 2
  end
  if profile ~= "standalone" then
    error("kalos-asciidoc-profile must be standalone or embedded")
  end

  local first = doc.blocks[1]
  if first and first.t == "Header" and first.level == 1 then
    doc.meta.title = pandoc.MetaInlines(first.content)
    doc.blocks:remove(1)
  end
  return doc:walk { Header = shift_standalone_header }, 1
end
