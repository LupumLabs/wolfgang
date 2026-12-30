-- Pandoc walks each pass bottom-up, so block lifting must precede inline math.
local sources_level

return {
  {
    Inlines = remove_math_separators,
  },
  {
    Para = convert_math_block,
    Plain = convert_math_block,
  },
  {
    Math = function(el)
      local rendered = latex_to_text(el.text)
      if rendered then return pandoc.Str(rendered) end
      if el.text:find("]", 1, true) then
        error("delimiter-sensitive math requires a block-capable Para or Plain container")
      end
    end,
    Para = observe_literal_dollars,
    Plain = observe_literal_dollars,
    Header = observe_literal_dollars,
    Strong = function(el)
      local txt = pandoc.utils.stringify(el)
      local marker = txt:match("^%[(.+)%]$")
      if marker then
        return pandoc.RawInline("asciidoc", "[" .. marker:upper() .. "]")
      end
    end,
    Link = collect_source,
  },
  {
    Pandoc = function(doc)
      local profiled
      profiled, sources_level = apply_asciidoc_profile(doc)
      return profiled
    end,
  },
  {
    Pandoc = function(doc)
      doc.blocks = normalize_list_structure(doc.blocks)
      return doc
    end,
  },
  {
    Blocks = reject_nested_sibling_lists,
  },
  {
    Pandoc = function(doc)
      use_default_top_level_decimal_styles(doc)
      if SAW_LITERAL_DOLLARS then
        pandoc.log.warn("literal $...$ text is not a DOCX math node; preserving it without normalization")
      end
      return append_sources(doc, sources_level)
    end,
  },
}
