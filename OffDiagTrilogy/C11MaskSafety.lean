module

public import OffDiagTrilogy.C11Multiplicity

@[expose] public section

/-! Lower checks on the partner counts. The branch proof only needs coverage.
For equality we additionally exhaust the simple paths of length ten in each
listed two-vertex graph, rejecting a path if its endpoints are adjacent. -/
open SimpleGraph Finset
namespace C11Extremal.Local
open Cert
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

def compatible (A B : Lab) : Prop :=
  ∀ L, checkCycle 13 15 (model 13 A B 13 13) L = false

def next (A B : Lab) (i : ℕ) : Lab :=
  if i < 13 then
    [(i+1)%13,(i+12)%13] ++ (if B.contains i then [13] else []) ++
      (if A.contains i then [14] else [])
  else if i = 13 then B else A

def avoid (adj : ℕ → Lab) (start : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, v, _ => !(adj v).contains start
  | k+1, v, seen => (adj v).all (fun w =>
    seen.testBit w || avoid adj start k w (seen ||| (1 <<< w)))

def safePair (A B : Lab) : Bool :=
  (List.range 15).all fun i => avoid (next A B) i 10 i (1 <<< i)

theorem allSafe : fours.all (fun r => r.partners.all (fun T => safePair r.A T)) = true := by
    decide +kernel

end C11Extremal.Local
