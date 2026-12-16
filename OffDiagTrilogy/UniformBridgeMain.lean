module

public import OffDiagTrilogy.UBMaximum
public import OffDiagTrilogy.UBHallPaths
public import OffDiagTrilogy.UBTight

@[expose] public section

/-! The uniform strong bridge for three-colourings of the complete graph. -/

open SimpleGraph
open scoped Classical

namespace UniformBridge

theorem uniform_strong_bridge (k : ℕ) (hk : 4 ≤ k)
    (c : Fin 3 → SimpleGraph (Fin (8 * k + 1)))
    (hcov : ∀ u v : Fin (8 * k + 1), u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin (8 * k + 1), ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (hno : ∀ i : Fin 3, ¬ (SimpleGraph.cycleGraph (2 * k + 1) ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin (8 * k + 1)),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 3 * k := by
  refine Reduction.maximum_bound hk (Fintype.card_fin _) ?_ ?_ ?_ ?_ c hcov hdisj hno
  · intro G P W A a ha np noG cl ds ap na
    exact maximal_forest_trim hk ha np noG cl ds ap na
  · intro R B G A U H T j u v hj jk ds hu hv ne sub nu nv nh cov pairs sep four row width
    exact hall_paths hk hj jk ds hu hv ne sub nu nv nh cov pairs sep four row width
  · intro G Q Y b hb nq noG cl ds
    exact few_high_green hk hb nq noG cl ds
  · intro R G Q Y A U nq ny qy cl noG noR high cov ds ind bound path
    exact tight_clique_conflict hk qy nq ny cl noG noR high cov ds ind bound path

theorem uniform_strong_bridge_iSup (k : ℕ) (hk : 4 ≤ k)
    (c : Fin 3 → SimpleGraph (Fin (8 * k + 1)))
    (hcol : (⊤ : SimpleGraph (Fin (8 * k + 1))) = ⨆ i, c i ∧
      ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j))
    (hno : ∀ i : Fin 3, ¬ (SimpleGraph.cycleGraph (2 * k + 1) ⊑ c i)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin (8 * k + 1)),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 3 * k := by
  refine uniform_strong_bridge k hk c ?_ ?_ hno
  · intro x y ne
    rw [← SimpleGraph.iSup_adj, ← hcol.1]
    exact ne
  · intro i j ne x y h
    exact SimpleGraph.disjoint_left.mp (hcol.2 i j ne) x y h.1 h.2

end UniformBridge
