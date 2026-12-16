module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

/-! Local bounds on a shortest long odd cycle. -/
open SimpleGraph Finset
namespace C11Extremal

def chordCap (n : ℕ) : ℕ := if n ≤ 15 then 12 else if n = 17 then 9 else 8
def exteriorCap (n : ℕ) : ℕ := if n ≤ 15 then 6 else if n = 17 then 5 else 4

def ChordBound (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ {S : VS} {n : ℕ} {f : Fin n → V}, Cyc G S f → 13 ≤ n → n ≤ 41 → n % 2 = 1 →
    (∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k) →
    edges G (verts f) ≤ n + chordCap n

def ExteriorBound (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ {S : VS} {n : ℕ} {f : Fin n → V} {x : V}, Cyc G S f → 13 ≤ n → n ≤ 41 → n % 2 = 1 →
    (∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k) →
    x ∈ S \ verts f → deg G (verts f) x ≤ exteriorCap n

end C11Extremal
