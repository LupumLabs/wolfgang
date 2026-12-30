-- Normalize DOCX list structure before the AsciiDoc writer serializes it.

local ZERO_WIDTH_SPACE = "\226\128\139"

local function remove_math_separators(inlines)
  local normalized = pandoc.Inlines({})
  local follows_math = false
  for _, inline in ipairs(inlines) do
    if not (follows_math and inline.t == "Str"
            and inline.text == ZERO_WIDTH_SPACE) then
      normalized:insert(inline)
      follows_math = inline.t == "Math"
    end
  end
  return normalized
end

local function is_code_only_bullet_list(block)
  return block.t == "BulletList"
         and #block.content == 1
         and #block.content[1] == 1
         and block.content[1][1].t == "CodeBlock"
end

local function is_list(block)
  return block.t == "BulletList"
         or block.t == "OrderedList"
         or block.t == "DefinitionList"
end

local function is_writer_silent(block)
  local rendered = pandoc.write(pandoc.Pandoc({block}), "asciidoc")
  return not rendered:find("%S")
end

local function output_blocks(blocks)
  local output = pandoc.Blocks({})
  for _, block in ipairs(blocks) do
    if not is_writer_silent(block) then output:insert(block) end
  end
  return output
end

local function merge_code_only_bullet_continuations(blocks)
  local normalized = pandoc.Blocks({})
  for _, block in ipairs(blocks) do
    local previous = normalized[#normalized]
    if previous and previous.t == "BulletList"
       and #previous.content > 0
       and is_code_only_bullet_list(block) then
      local last_item = previous.content[#previous.content]
      last_item:insert(block.content[1][1])
    else
      normalized:insert(block)
    end
  end
  return normalized
end

local function separate_sibling_lists(blocks)
  local separated = pandoc.Blocks({})
  for _, block in ipairs(blocks) do
    local previous = separated[#separated]
    if previous and is_list(previous) and is_list(block) then
      separated:insert(pandoc.RawBlock("asciidoc", "//\n\n"))
    end
    separated:insert(block)
  end
  return separated
end

local function reject_nested_sibling_lists(blocks)
  local merged = merge_code_only_bullet_continuations(output_blocks(blocks))
  for index = 2, #merged do
    if is_list(merged[index - 1]) and is_list(merged[index]) then
      error("adjacent sibling lists outside the document root cannot be represented safely")
    end
  end
  return merged
end

local function normalize_list_structure(blocks)
  return separate_sibling_lists(
    merge_code_only_bullet_continuations(output_blocks(blocks))
  )
end

local function use_default_top_level_decimal_styles(doc)
  for _, block in ipairs(doc.blocks) do
    if block.t == "OrderedList" and block.style == "Decimal" then
      block.style = "DefaultStyle"
    end
  end
end
