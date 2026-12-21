import Lean

open Lean Elab Command

-- Only the emitted attribute spelling is admitted below. It has no elaborator here.
syntax (name := readingsDiscriminant) "discriminant" ident : attr

-- Recognize the emitted numeric literals without loading Aeneas's term macros.
syntax:max (name := readingsU8Literal) num noWs "#u8" : term
syntax:max (name := readingsU16Literal) num noWs "#u16" : term
syntax:max (name := readingsU32Literal) num noWs "#u32" : term
syntax:max (name := readingsU64Literal) num noWs "#u64" : term
syntax:max (name := readingsUsizeLiteral) num noWs "#usize" : term

private structure Expected where
  name : String
  kind : String
  source : String
  deriving FromJson

-- These are the declaration and term forms used by the pinned Readings output.
private def supportedNodes : List Name := [
  `null, `choice, `group, `hygieneInfo, `«term_=_», `«term_!=_», `«term{_}», `«term¬_»,
  `«term_&&_», `«term_||_», `«term_&&&_», `«term_|||_», `«term~~~_»,
  `«term_^^^_», `«term[_]»,
  `«term_>_», `«term_<_», `«term_≥_», `«term_≤_», `«term_-_», `«term_+_», `«term_*_»,
  `Lean.Parser.Command.declaration, `Lean.Parser.Command.declModifiers, `Lean.Parser.Command.docComment,
  `Lean.Parser.Command.declId, `Lean.Parser.Command.optDeclSig, `Lean.Parser.Command.definition,
  `Lean.Parser.Command.declValSimple, `Lean.Parser.Command.structure, `Lean.Parser.Command.structureTk,
  `Lean.Parser.Command.structFields, `Lean.Parser.Command.structSimpleBinder, `Lean.Parser.Command.inductive,
  `Lean.Parser.Command.ctor, `Lean.Parser.Command.optDeriving, `Lean.Parser.Termination.suffix,
  `Lean.Parser.Term.app, `Lean.Parser.Term.arrow, `Lean.Parser.Term.explicitBinder,
  `Lean.Parser.Term.typeSpec, `Lean.Parser.Term.letConfig,
  `Lean.Parser.Term.paren, `Lean.Parser.Term.hygienicLParen, `Lean.Parser.Term.tuple, `Lean.Parser.Term.do,
  `Lean.Parser.Term.doSeqIndent, `Lean.Parser.Term.doSeqItem, `Lean.Parser.Term.doLetArrow, `Lean.Parser.Term.doIdDecl,
  `Lean.Parser.Term.doPatDecl, `Lean.Parser.Term.doExpr, `Lean.Parser.Term.doIf, `Lean.Parser.Term.doIfProp,
  `Lean.Parser.Term.doNested, `Lean.Parser.Term.doMatch, `Lean.Parser.Term.matchDiscr, `Lean.Parser.Term.matchAlts,
  `Lean.Parser.Term.matchAlt, `Lean.Parser.Term.optEllipsis, `Lean.Parser.Term.structInst,
  `Lean.Parser.Term.structInstFields, `Lean.Parser.Term.structInstField, `Lean.Parser.Term.structInstFieldDef,
  `Lean.Parser.Term.structInstLVal
]

-- Aeneas discards the Option payload when the existing value is returned.
private def optionDiscardPattern : Syntax → Bool
  | .node _ `null #[.node _ `null #[.node _ `Lean.Parser.Term.app #[
      .ident _ raw `some [], .node _ `null #[.node _ `Lean.Parser.Term.hole #[.atom _ "_"]]]]] =>
    raw.toString == "some"
  | _ => false

private partial def unsupportedNode : Syntax → Option Name
  | .node _ `Lean.Parser.Term.matchAlt #[.atom _ "|", patterns, .atom _ "=>", result] =>
    if optionDiscardPattern patterns then unsupportedNode result
    else #[patterns, result].findSome? unsupportedNode
  | .node _ `readingsU8Literal #[.node _ `num #[.atom _ _], .atom _ "#u8"] => none
  | .node _ `readingsU16Literal #[.node _ `num #[.atom _ _], .atom _ "#u16"] => none
  | .node _ `readingsU32Literal #[.node _ `num #[.atom _ _], .atom _ "#u32"] => none
  | .node _ `readingsU64Literal #[.node _ `num #[.atom _ _], .atom _ "#u64"] => none
  | .node _ `readingsUsizeLiteral #[.node _ `num #[.atom _ _], .atom _ "#usize"] => none
  -- Aeneas spells the widening-cast targets with dotted identifiers.
  | .node _ `Lean.Parser.Term.dotIdent #[.atom _ ".", .ident _ spelling _ _] =>
    match spelling.toString with
    | "U32" | "U64" | "I32" => none
    | _ => some `Lean.Parser.Term.dotIdent
  | .node _ kind args =>
    if supportedNodes.contains kind then args.findSome? unsupportedNode else some kind
  | _ => none

private def checkCommand (env : Environment) (expected : Expected) : Except String Unit := do
  let parsed ← Parser.runParserCategory env `command expected.source expected.name
  let declaration := parsed[1]
  let expectedKind ← match expected.kind with
    | "def" => pure `Lean.Parser.Command.definition
    | "structure" => pure `Lean.Parser.Command.structure
    | "inductive" => pure `Lean.Parser.Command.inductive
    | _ => throw "unexpected requested declaration kind"
  unless parsed.isOfKind `Lean.Parser.Command.declaration && declaration.isOfKind expectedKind &&
      declaration[1][0].getId == Name.mkSimple expected.name do
    throw "expected exactly the named declaration"
  let modifiers := parsed[0]
  unless modifiers[0][0].isOfKind `Lean.Parser.Command.docComment do
    throw "expected a declaration doc comment"
  let attributes := modifiers[1]
  let attributesMatch := if expected.kind == "inductive" then
      attributes.getNumArgs == 1 && attributes[0].isOfKind `Lean.Parser.Term.attributes &&
        attributes.reprint.map (·.trimAscii.toString) == some "@[discriminant isize]"
    else attributes.getNumArgs == 0
  unless attributesMatch &&
      (modifiers.getArgs.extract 2 modifiers.getNumArgs).all (·.getNumArgs == 0) do
    throw "unexpected declaration modifiers"
  -- The outer slot is the only place where attribute syntax is admitted.
  let checkedSyntax := parsed.modifyArg 0 (·.setArg 1 .missing)
  if let some kind := unsupportedNode checkedSyntax then
    throw s!"unexpected generated syntax {kind}"

-- Parse data in the core environment. The input declarations are never elaborated.
elab "checkReadingsSyntax" : command => do
  let some input ← IO.getEnv "ETHOS_READINGS_SYNTAX_INPUT"
    | throwError "expected a Readings syntax input file"
  let .ok (commands : Array Expected) := Json.parse (← IO.FS.readFile input) >>= fromJson?
    | throwError "invalid Readings syntax input"
  let env ← getEnv
  for command in commands do
    if let .error error := checkCommand env command then
      throwError "{command.name}: {error}"

checkReadingsSyntax
