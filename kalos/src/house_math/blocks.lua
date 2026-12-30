-- Lift display and delimiter-sensitive math into block-safe AsciiDoc.

local function display_block(el)
  local body = {}
  local rendered = latex_to_text(el.text)
  if not rendered then return nil end
  for line in (rendered .. "\n"):gmatch("([^\n]*)\n") do
    if line ~= "" then body[#body + 1] = "  " .. line end
  end
  return pandoc.RawBlock("asciidoc", table.concat(body, "\n") .. "\n\n")
end

local function latexmath_block(el)
  local delimiter = "++++"
  local padded = "\n" .. el.text .. "\n"
  while padded:find("\n" .. delimiter .. "\n", 1, true) do
    delimiter = delimiter .. "+"
  end
  return pandoc.RawBlock("asciidoc", "[latexmath]\n" .. delimiter .. "\n"
                         .. el.text .. "\n" .. delimiter .. "\n")
end

local function split_sensitive_math(el)
  local blocks, pending = {}, {}
  local constructor = el.t == "Plain" and pandoc.Plain or pandoc.Para
  local split = false

  local function flush()
    if #pending == 0 then return end
    blocks[#blocks + 1] = constructor(pending)
    pending = {}
  end

  for _, inline in ipairs(el.content) do
    local sensitive = inline.t == "Math" and not latex_to_text(inline.text)
                      and inline.text:find("]", 1, true)
    if sensitive then
      split = true
      flush()
      blocks[#blocks + 1] = latexmath_block(inline)
    else
      pending[#pending + 1] = inline
    end
  end
  if not split then return nil end
  flush()
  return blocks
end

local function convert_math_block(el)
  if #el.content == 1 and el.content[1].t == "Math"
     and el.content[1].mathtype == "DisplayMath" then
    return display_block(el.content[1]) or latexmath_block(el.content[1])
  end
  return split_sensitive_math(el)
end
