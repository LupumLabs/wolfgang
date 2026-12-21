import Ethos.Verification.ExchangeScale

namespace Ethos.Verification.ExchangeScaleOracle

open ExchangeScale

/-! Test the indexed checker against the simple cycles of three goods. -/

private def factor (encoding position : Nat) : ℚ≥0 :=
  match (encoding / 4^position) % 4 with
  | 0 => 0
  | 1 => 1/2
  | 2 => 1
  | _ => 2

private def comparisons : List (Fin 3 × Fin 3) := [(0,1), (1,0), (0,2), (2,0), (1,2), (2,1)]

private def bounds (encoding : Nat) : List (Bound (Fin 3)) :=
  comparisons.zipIdx.filterMap fun ((src, dst), position) =>
    let q := factor encoding position
    if h : 0 < q then some ⟨src, dst, q, h⟩ else none

private def cyclesFit (encoding : Nat) : Bool :=
  let ab := factor encoding 0
  let ba := factor encoding 1
  let ac := factor encoding 2
  let ca := factor encoding 3
  let bc := factor encoding 4
  let cb := factor encoding 5
  decide (ab * ba ≤ 1 ∧ ac * ca ≤ 1 ∧ bc * cb ≤ 1 ∧ ab * bc * ca ≤ 1 ∧ ac * cb * ba ≤ 1)

private def chain (links : Nat) : List (Bound (Fin (links + 1))) :=
  (List.finRange links).map fun i => ⟨i.castSucc, i.succ, 2, by decide⟩

private def verify : IO Unit := do
  if let some counterexample :=
      (List.range (4^6)).find? (fun i => check (bounds i) != cyclesFit i) then
    throw (IO.userError s!"Cycle mismatch for encoding {counterexample}")
  IO.println "Compared 4,096 three-good networks with direct simple-cycle enumeration."
  let network := chain 31
  let some prepared := prepare network
    | throw (IO.userError "The 32-good chain was rejected")
  let endpoint : ℚ≥0 := 2^31
  let some witness := prepared.anchoredScale 0 31 endpoint
    | throw (IO.userError "The path endpoint has no witness")
  if witness[0] != 1 || witness[31] != endpoint then
    throw (IO.userError "The endpoint witness does not preserve the anchors")
  if !network.all (fun e => decide (witness[e.src.val] * e.factor ≤ witness[e.dst.val])) then
    throw (IO.userError "The endpoint witness violates a chain bound")
  if (prepared.anchoredScale 0 31 1).isSome then
    throw (IO.userError "A ratio below the path endpoint was admitted")
  let isolatedLoop : Bound (Fin 32) := ⟨31, 31, 2, by decide⟩
  if (prepare [isolatedLoop]).isSome then
    throw (IO.userError "Last-index amplifying loop was admitted")
  IO.println "Verified the 32-good chain's endpoint and both rejection controls."

#eval verify

end Ethos.Verification.ExchangeScaleOracle
