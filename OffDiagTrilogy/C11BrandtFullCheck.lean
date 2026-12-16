module

public import OffDiagTrilogy.C11BrandtFullData

@[expose] public section

/-! Six neighbors on a twelve-cycle. The six mixed-parity masks each allow at
most 19 edges among the twelve vertices. For the two alternating masks,
every same-parity edge closes an eleven-cycle. -/

open SimpleGraph Finset
namespace C11Extremal.Brandt
open Cert
set_option maxHeartbeats 3000000
namespace Full

def test (t : List ℕ) (k a b : ℕ) : Bool :=
  if a < 12 then
    if b < 12 then rim 12 a b || key 12 a b == k else t.contains a
  else b < 12 && t.contains b

def permitted (b : Blocks) : List (Fin 12 × Fin 12) :=
  ((List.finRange 12).product (List.finRange 12)).filter fun p =>
    p.1 != p.2 && !(bits b).testBit (key 12 p.1 p.2)

def accepted (t : List ℕ) (b : Blocks) : Bool :=
  b.all (fun p => checkCycle 12 13 (test t p.1) (decode p.2)) &&
    ((permitted b).length ≤ 38 ||
      ((permitted b).all (fun p => p.1.val % 2 != p.2.val % 2) &&
      (List.range 2).any (fun c => (List.range 12).all (fun i => t.contains i == (i % 2 == c)))))

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

theorem allAccepted : rows.all (fun r => accepted r.1 r.2) = true := by decide +kernel

theorem rowCover : explore (allow 12)
    (fun t => t.length < 6 || rows.any (fun r => r.1 == t)) [] (List.range 12) = true := by
  decide +kernel

end Full
end C11Extremal.Brandt
