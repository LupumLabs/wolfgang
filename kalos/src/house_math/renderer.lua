-- Render the safe subset of Pandoc Math as house-style text.

local SAW_LITERAL_DOLLARS = false

local SYM = {
  ["\\rightarrow"] = "→", ["\\leftarrow"] = "←", ["\\mapsto"] = "↦",
  ["\\Rightarrow"] = "⇒", ["\\Longrightarrow"] = "⟹",
  ["\\Leftrightarrow"] = "⇔", ["\\Longleftrightarrow"] = "⟺",
  ["\\leq"] = "≤", ["\\geq"] = "≥", ["\\neq"] = "≠", ["\\equiv"] = "≡",
  ["\\approx"] = "≈", ["\\cong"] = "≅", ["\\sim"] = "∼",
  ["\\in"] = "∈", ["\\notin"] = "∉", ["\\ni"] = "∋",
  ["\\subseteq"] = "⊆", ["\\subset"] = "⊂", ["\\supseteq"] = "⊇",
  ["\\cap"] = "∩", ["\\cup"] = "∪", ["\\setminus"] = "∖",
  ["\\land"] = "∧", ["\\wedge"] = "∧", ["\\lor"] = "∨", ["\\vee"] = "∨",
  ["\\neg"] = "¬", ["\\forall"] = "∀", ["\\exists"] = "∃",
  ["\\varnothing"] = "∅", ["\\emptyset"] = "∅",
  ["\\times"] = "×", ["\\cdot"] = "·", ["\\circ"] = "∘",
  ["\\ldots"] = "...", ["\\dots"] = "...", ["\\cdots"] = "...",
  ["\\vdash"] = "⊢", ["\\models"] = "⊨", ["\\prime"] = "'",
  ["\\mu"] = "μ", ["\\phi"] = "φ", ["\\varphi"] = "φ", ["\\kappa"] = "κ",
  ["\\tau"] = "τ", ["\\pi"] = "π", ["\\sigma"] = "σ", ["\\lambda"] = "λ",
  ["\\alpha"] = "α", ["\\beta"] = "β", ["\\gamma"] = "γ",
  ["\\delta"] = "δ", ["\\Delta"] = "Δ", ["\\Psi"] = "Ψ", ["\\psi"] = "ψ",
  ["\\varepsilon"] = "ε", ["\\epsilon"] = "ε", ["\\Sigma"] = "Σ",
  ["\\sum"] = "Σ", ["\\prod"] = "Π", ["\\int"] = "∫",
  ["\\infty"] = "∞", ["\\partial"] = "∂", ["\\nabla"] = "∇",
  ["\\lbrack"] = "[", ["\\rbrack"] = "]",
  ["\\lbrace"] = "{", ["\\rbrace"] = "}",
  ["\\langle"] = "⟨", ["\\rangle"] = "⟩",
  ["\\lfloor"] = "⌊", ["\\rfloor"] = "⌋",
  ["\\lceil"] = "⌈", ["\\rceil"] = "⌉",
  ["\\backslash"] = "∖", ["\\mid"] = "∣",
  ["\\bigcup"] = "⋃", ["\\bigcap"] = "⋂", ["\\bigvee"] = "⋁",
  ["\\bigwedge"] = "⋀", ["\\bigoplus"] = "⨁", ["\\ell"] = "ℓ",
  ["\\parallel"] = "∥", ["\\perp"] = "⟂", ["\\gg"] = "≫", ["\\ll"] = "≪",
}

local BB = { N = "ℕ", Z = "ℤ", Q = "ℚ", R = "ℝ", C = "ℂ", P = "ℙ" }

-- A control word outside this complete capability set remains native Math.
local SAFE_COMMAND = {}
for command in pairs(SYM) do SAFE_COMMAND[command:sub(2)] = true end
for _, command in ipairs({ "text", "mathbb", "mspace", "hspace", "quad",
                           "qquad" }) do
  SAFE_COMMAND[command] = true
end
SAFE_COMMAND.lbrace, SAFE_COMMAND.rbrace = nil, nil
local SAFE_CONTROL_SYMBOL = { [","] = true, [";"] = true, [":"] = true, ["!"] = true,
                              [" "] = true }

local function unwrap(s, cmd, f)
  local needle = "\\" .. cmd .. "{"
  while true do
    local a = s:find(needle, 1, true)
    if not a then return s end
    local open = a + #needle - 1
    local inner = s:match("%b{}", open)
    if not inner then return s end
    s = s:sub(1, a - 1) .. f(inner:sub(2, -2)) .. s:sub(open + #inner)
  end
end

local function tighten(s)
  return (s:gsub("%s+", ""))
end

-- Sentinels preserve selected braces and script token boundaries.
local KEEP_L, KEEP_R, END = "\1", "\2", "\3"

local function scripts(s)
  return (s:gsub("([_^])(%b{})", function(op, br)
    local inner = tighten(br:sub(2, -2))
    if inner == "" then return "" end
    if utf8.len(inner) == 1 or inner:match("^[%w]+$") then
      return op .. inner .. END
    end
    return op .. KEEP_L .. inner .. KEEP_R .. END
  end))
end

local function latex_to_text(tex)
  for command in tex:gmatch("\\([%a]+)") do
    if not SAFE_COMMAND[command] then return nil end
  end
  for symbol in tex:gmatch("\\([^%a])") do
    if not SAFE_CONTROL_SYMBOL[symbol] then return nil end
  end

  local s = tex
  s = unwrap(s, "text", function(x) return x end)
  local invalid_blackboard = false
  s = unwrap(s, "mathbb", function(x)
    local rendered = BB[x]
    if not rendered then invalid_blackboard = true end
    return rendered or x
  end)
  if invalid_blackboard then return nil end

  s = s:gsub("\\mspace%b{}", " "):gsub("\\hspace%b{}", " ")
  s = s:gsub("\\quad", " "):gsub("\\qquad", "  ")
  s = s:gsub("\\[,;:!]", ""):gsub("\\ ", " ")

  local names = {}
  for k in pairs(SYM) do names[#names + 1] = k end
  table.sort(names, function(a, b) return #a > #b end)
  for _, k in ipairs(names) do
    s = s:gsub(k:gsub("\\", "%%\\") .. "(%A)", SYM[k] .. "%1")
    s = s:gsub(k:gsub("\\", "%%\\") .. "$", SYM[k])
  end

  s = s:gsub("\\{", KEEP_L):gsub("\\}", KEEP_R)
  s = scripts(s)
  if s:find("\\", 1, true) or s:find("[{}]") then return nil end
  s = s:gsub(END .. "(%w)", " %1"):gsub(END, "")
  s = s:gsub(KEEP_L, "{"):gsub(KEEP_R, "}")

  local lines = {}
  for line in (s .. "\n"):gmatch("([^\n]*)\n") do
    line = line:gsub("%s+", " "):gsub("^%s+", ""):gsub("%s+$", "")
    line = line:gsub("%s+([,;%)%]])", "%1"):gsub("([%(%[])%s+", "%1")
    line = line:gsub("{%s+", "{"):gsub("%s+}", "}"):gsub(":%s+=", ":=")
    lines[#lines + 1] = line
  end
  while #lines > 0 and lines[#lines] == "" do table.remove(lines) end
  return table.concat(lines, "\n")
end
