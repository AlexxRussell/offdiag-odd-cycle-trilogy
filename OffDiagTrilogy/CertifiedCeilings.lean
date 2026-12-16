module

public import Mathlib
public import OffDiagTrilogy.OffDiagDefs
public import OffDiagTrilogy.CoprimeStability
public import OffDiagTrilogy.Piece3Unconditional
public import OffDiagTrilogy.SparseBranchB
public import OffDiagTrilogy.C11DenseBranchA

@[expose] public section

/-!
# Certified Extremal Ceiling Wrappers

Re-exports the unconditionally Lean-certified extremal edge ceilings for `C_9`-free graphs on
`Fin 33` (`α ≤ 12 ⇒ e ≤ 175`) and `C_{11}`-free graphs on `Fin 41` (`α ≤ 15 ⇒ e ≤ 273`) under
a uniform `OffDiagOdd` interface.
-/

namespace OffDiagOdd

open SimpleGraph Finset

/-- Certified `C_9`-free extremal ceiling on `Fin 33` with `α(G) ≤ 12`: `e(G) ≤ 175`. -/
theorem c9_free_edge_le_175 (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 9 ⊑ G))
    (halpha : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12) :
    G.edgeFinset.card ≤ 175 := by
  by_cases hdense : ∃ A B : Finset (Fin 33), R3C9Piece3.DenseSeed G A B
  · obtain ⟨A, B, hseed⟩ := hdense
    exact (R3C9Piece3.piece3_dense_bipartite_le_173_uncond hno halpha hseed).trans (by decide)
  · push Not at hdense
    exact R3C9BranchB.sparse_branchB_le_175 G hno halpha fun A B hdisj hA5 hB5 hiA hiB =>
      Nat.lt_of_not_ge fun hge => hdense A B ⟨hdisj, hA5, hB5, hiA, hiB, hge⟩

/-- Certified `C_{11}`-free extremal ceiling on `Fin 41` with `α(G) ≤ 15`: `e(G) ≤ 273`. -/
theorem c11_free_edge_le_273 (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 11 ⊑ G))
    (halpha : ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15) :
    G.edgeFinset.card ≤ 273 :=
  C11Extremal.edge_le_273 G hno halpha


end OffDiagOdd
