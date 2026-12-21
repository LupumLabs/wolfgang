import Aeneas
import Lean

open Lean

private partial def syntaxJson : Syntax → Json
  | .missing => Json.arr #[Json.str "missing"]
  | .node _ kind args => Json.arr
      (#[Json.str "node", Json.str (repr kind).pretty] ++ args.map syntaxJson)
  | .atom _ value => Json.arr #[Json.str "atom", Json.str value]
  | .ident _ raw value resolved => Json.arr
      #[Json.str "ident", Json.str raw.toString, Json.str (repr value).pretty,
        Json.str (repr resolved).pretty]

private def require {T : Type} (value : Except String T) : IO T :=
  match value with
  | .ok result => pure result
  | .error message => throw (IO.userError message)

unsafe def main (args : List String) : IO UInt32 := do
  let [input] := args | throw (IO.userError "expected one JSON input path")
  let values ← require <| (← require <| Json.parse (← IO.FS.readFile input)).getArr?
  enableInitializersExecution
  let env ← importModules #[{ module := `Aeneas }] {} (loadExts := true)
  let result ← values.mapM fun value => do
    let source ← require value.getStr?
    let parsed ← require <| Parser.runParserCategory env `command source
    pure (syntaxJson parsed)
  IO.println (Json.arr result).compress
  pure 0
