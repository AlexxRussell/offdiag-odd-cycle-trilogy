import ABMaximum
import ABOrder25

/-!
# Independence bounds for one five-cycle and two equal odd cycles

`Bridge.maximum_bound` maximizes over all colors before choosing the two
remaining colors. The palette keeps the actual forbidden lengths throughout.
The general proof combines the uniform forest and Hall theorems with
a second thinning for the five-cycle. At order 25 the proof instead uses
explicit four- and six-edge paths and a separate analysis of the 6+4 split.
-/

open SimpleGraph

namespace OffDiagOdd

theorem asymmetric_bridge_c5_ge4 (a : ℕ) (ha : 4 ≤ a)
    (c : Fin 3 → SimpleGraph (Fin (8 * a + 1)))
    (hcov : ∀ u v : Fin (8 * a + 1), u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin (8 * a + 1), ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (h0 : ¬ (SimpleGraph.cycleGraph 5 ⊑ c 0))
    (h1 : ¬ (SimpleGraph.cycleGraph (2 * a + 1) ⊑ c 1))
    (h2 : ¬ (SimpleGraph.cycleGraph (2 * a + 1) ⊑ c 2)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin (8 * a + 1)),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 3 * a :=
  Bridge.maximum_bound (Bridge.large ha (Fintype.card_fin _)) c hcov hdisj h0 h1 h2

#print axioms OffDiagOdd.asymmetric_bridge_c5_ge4

theorem asymmetric_bridge_c5_3
    (c : Fin 3 → SimpleGraph (Fin 25))
    (hcov : ∀ u v : Fin 25, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 25, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (h0 : ¬ (SimpleGraph.cycleGraph 5 ⊑ c 0))
    (h1 : ¬ (SimpleGraph.cycleGraph 7 ⊑ c 1))
    (h2 : ¬ (SimpleGraph.cycleGraph 7 ⊑ c 2)) :
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ (c 0).Adj u v) → I.card ≤ 9) ∧
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ (c 1).Adj u v) → I.card ≤ 9) ∧
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ (c 2).Adj u v) → I.card ≤ 9) := by
  have bound := Bridge.maximum_bound (Bridge.Seven.order25 (Fintype.card_fin 25))
    c hcov hdisj h0 h1 h2
  exact ⟨bound 0,bound 1,bound 2⟩

#print axioms OffDiagOdd.asymmetric_bridge_c5_3

end OffDiagOdd
