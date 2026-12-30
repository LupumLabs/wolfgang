-- Detect literal dollar math without rewriting Pandoc-owned prose escapes.

local TEXT_CONTAINER = { Emph = true, Underline = true, Strong = true,
                         Strikeout = true, Superscript = true, Subscript = true,
                         SmallCaps = true, Quoted = true, Cite = true, Link = true,
                         Image = true, Span = true }

local function block_text(el)
  local parts = {}
  local function append(inlines)
    for _, inline in ipairs(inlines) do
      if inline.t == "Str" then
        parts[#parts + 1] = inline.text
      elseif inline.t == "Space" then
        parts[#parts + 1] = " "
      elseif inline.t == "SoftBreak" or inline.t == "LineBreak" then
        parts[#parts + 1] = "\n"
      elseif TEXT_CONTAINER[inline.t] then
        append(inline.content)
      end
    end
  end
  append(el.content)
  return table.concat(parts)
end

local function contains_literal_dollar_math(el)
  local text = block_text(el)
  if text:match("%$%$.-%$%$") then return true end
  local from = 1
  while true do
    local first, last, inner = text:find("%$([^$]-)%$", from)
    if not first then return false end
    local before = text:sub(first - 1, first - 1)
    local after = text:sub(last + 1, last + 1)
    local is_single = before ~= "$" and text:sub(first + 1, first + 1) ~= "$"
                      and after ~= "$"
    local closes_here = after == "" or after:match("[%s%p]")
    if is_single and inner:match("%S") and closes_here then return true end
    from = first + 1
  end
end

local function observe_literal_dollars(el)
  SAW_LITERAL_DOLLARS = SAW_LITERAL_DOLLARS or contains_literal_dollar_math(el)
end
