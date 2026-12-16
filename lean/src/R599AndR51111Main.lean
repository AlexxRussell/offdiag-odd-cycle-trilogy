import Mathlib
import OffDiagDefs
import CertifiedCeilings
import AsymmetricBridgeC5
import C5FreeCeiling

/-!
# End-to-End Stock Lean `4.33.1` Proofs of `R(C_5, C_9, C_9) = 33` and `R(C_5, C_{11}, C_{11}) = 41`

Combines:
1. Universal 4-block lower bound (`OffDiagDefs.offdiag_odd_ramsey_eq_of_upper`, `blockGraph`),
2. Unconditional Asymmetric Strong Bridge (`AsymmetricBridgeC5.asymmetric_bridge_c5_ge4`),
3. Unconditional `C_5`-free edge ceilings (`C5FreeCeiling.c5_free_edge_le_177_of_33_12` and
   `C5FreeCeiling.c5_free_edge_le_273_of_41_15`),
4. Unconditional certified `C_9`-free and `C_{11}`-free edge ceilings
   (`CertifiedCeilings.c9_free_edge_le_175` and `CertifiedCeilings.c11_free_edge_le_273`),
5. Edge-counting pigeonhole (`OffDiagDefs.edge_sum_eq_choose`: `177 + 175 + 175 = 527 < 528`
   and `273 + 273 + 273 = 819 < 820`).

Also exports completely definition-free raw `Fin N → Fin N → Fin 3` upper and lower bound theorems.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace OffDiagOdd

open SimpleGraph Finset

private lemma cov_of_isEdgeColouring {N : ℕ} {c : Fin 3 → SimpleGraph (Fin N)}
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c) :
    ∀ u v : Fin N, u ≠ v → ∃ i : Fin 3, (c i).Adj u v := by
  intro u v hne
  have htop : (⊤ : SimpleGraph (Fin N)).Adj u v := hne
  rw [hcol.1] at htop
  simpa [iSup, SimpleGraph.sSup_adj] using htop

private lemma disj_of_isEdgeColouring {N : ℕ} {c : Fin 3 → SimpleGraph (Fin N)}
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c) :
    ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin N, ¬ ((c i).Adj u v ∧ (c j).Adj u v) := by
  intro i j hij u v ⟨h1, h2⟩
  have hbot : (c i ⊓ c j).Adj u v := ⟨h1, h2⟩
  rw [disjoint_iff.mp (hcol.2 i j hij)] at hbot
  exact hbot

/-- **Upper Bound on `K_{33}`:** Every 3-edge-coloring of `K_{33}` contains a `C_5` in color 0,
    a `C_9` in color 1, or a `C_9` in color 2. -/
theorem r_c5_c9_c9_upper_33
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 33)) c) :
    (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 9 ⊑ c 1) ∨ (cycleGraph 9 ⊑ c 2) := by
  classical
  by_contra hno
  have h0 : ¬ (cycleGraph 5 ⊑ c 0) := fun h => hno (Or.inl h)
  have h1 : ¬ (cycleGraph 9 ⊑ c 1) := fun h => hno (Or.inr (Or.inl h))
  have h2 : ¬ (cycleGraph 9 ⊑ c 2) := fun h => hno (Or.inr (Or.inr h))
  have hbridge := asymmetric_bridge_c5_ge4 4 (by decide) c
    (cov_of_isEdgeColouring hcol) (disj_of_isEdgeColouring hcol) h0 h1 h2
  have he0 : (c 0).edgeFinset.card ≤ 177 := c5_free_edge_le_177_of_33_12 (c 0) h0 (hbridge 0)
  have he1 : (c 1).edgeFinset.card ≤ 175 := c9_free_edge_le_175 (c 1) h1 (hbridge 1)
  have he2 : (c 2).edgeFinset.card ≤ 175 := c9_free_edge_le_175 (c 2) h2 (hbridge 2)
  have hsum := edge_sum_eq_choose c hcol
  omega

/-- **UNCONDITIONAL MAIN THEOREM 1 (`R(C_5, C_9, C_9) = 33`):** -/
theorem r_c5_c9_c9_eq_33 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 9) (cycleGraph 9) = 33 :=
  offdiag_odd_ramsey_eq_of_upper 4 2 4 (by decide) (by decide) (by decide) r_c5_c9_c9_upper_33

/-- **Upper Bound on `K_{41}`:** Every 3-edge-coloring of `K_{41}` contains a `C_5` in color 0,
    a `C_{11}` in color 1, or a `C_{11}` in color 2. -/
theorem r_c5_c11_c11_upper_41
    (c : Fin 3 → SimpleGraph (Fin 41))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 41)) c) :
    (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 11 ⊑ c 1) ∨ (cycleGraph 11 ⊑ c 2) := by
  classical
  by_contra hno
  have h0 : ¬ (cycleGraph 5 ⊑ c 0) := fun h => hno (Or.inl h)
  have h1 : ¬ (cycleGraph 11 ⊑ c 1) := fun h => hno (Or.inr (Or.inl h))
  have h2 : ¬ (cycleGraph 11 ⊑ c 2) := fun h => hno (Or.inr (Or.inr h))
  have hbridge := asymmetric_bridge_c5_ge4 5 (by decide) c
    (cov_of_isEdgeColouring hcol) (disj_of_isEdgeColouring hcol) h0 h1 h2
  have he0 : (c 0).edgeFinset.card ≤ 273 := c5_free_edge_le_273_of_41_15 (c 0) h0 (hbridge 0)
  have he1 : (c 1).edgeFinset.card ≤ 273 := c11_free_edge_le_273 (c 1) h1 (hbridge 1)
  have he2 : (c 2).edgeFinset.card ≤ 273 := c11_free_edge_le_273 (c 2) h2 (hbridge 2)
  have hsum := edge_sum_eq_choose c hcol
  omega

/-- **UNCONDITIONAL MAIN THEOREM 2 (`R(C_5, C_{11}, C_{11}) = 41`):** -/
theorem r_c5_c11_c11_eq_41 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 11) (cycleGraph 11) = 41 :=
  offdiag_odd_ramsey_eq_of_upper 5 2 5 (by decide) (by decide) (by decide) r_c5_c11_c11_upper_41

/-- Helper: convert `cycleGraph L ⊑ G` into an explicit injective `Fin L → Fin N` cycle. -/
private lemma raw_cycle_of_copy {N L : ℕ} (hL : 3 ≤ L) {f : Fin N → Fin N → Fin 3}
    {col : Fin 3} (hsym : ∀ u v, f u v = f v u)
    (hcopy : cycleGraph L ⊑
      ({ Adj := fun u v => u ≠ v ∧ f u v = col
         symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
         loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph (Fin N))) :
    ∃ v : Fin L → Fin N, Function.Injective v ∧
      ∀ i : Fin L, v i ≠ v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∧
        f (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = col := by
  obtain ⟨φ⟩ := hcopy
  refine ⟨fun i => φ i, fun x y h => φ.injective h, fun i => ?_⟩
  have hstep := cycleGraph_adj_mod hL i.val
  have hi : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hi] at hstep
  exact φ.toHom.map_rel hstep

/-- **Definition-Free Raw Upper Bound (`K_{33} → (C_5, C_9, C_9)`):** -/
theorem raw_r_c5_c9_c9_upper_33
    (f : Fin 33 → Fin 33 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    (∃ v : Fin 5 → Fin 33, Function.Injective v ∧
        ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∨
    (∃ v : Fin 9 → Fin 33, Function.Injective v ∧
        ∀ i : Fin 9, v i ≠ v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 1) ∨
    (∃ v : Fin 9 → Fin 33, Function.Injective v ∧
        ∀ i : Fin 9, v i ≠ v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 2) := by
  let c : Fin 3 → SimpleGraph (Fin 33) := fun col =>
    { Adj := fun u v => u ≠ v ∧ f u v = col
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 33)) c := by
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [top_adj, iSup, SimpleGraph.sSup_adj, Set.mem_range, exists_exists_eq_and, c]
      exact ⟨fun hne => ⟨f u v, hne, rfl⟩, fun ⟨_, hne, _⟩ => hne⟩
    · intro i j hij
      rw [disjoint_iff]
      ext u v
      simp only [inf_adj, bot_adj, iff_false, not_and, c]
      rintro ⟨_, h1⟩ _ h2
      exact hij (h1.symm.trans h2)
  rcases r_c5_c9_c9_upper_33 c hcol with h0 | h1 | h2
  · exact Or.inl (raw_cycle_of_copy (by decide) hsym h0)
  · exact Or.inr (Or.inl (raw_cycle_of_copy (by decide) hsym h1))
  · exact Or.inr (Or.inr (raw_cycle_of_copy (by decide) hsym h2))

/-- **Definition-Free Raw Upper Bound (`K_{41} → (C_5, C_{11}, C_{11})`):** -/
theorem raw_r_c5_c11_c11_upper_41
    (f : Fin 41 → Fin 41 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    (∃ v : Fin 5 → Fin 41, Function.Injective v ∧
        ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∨
    (∃ v : Fin 11 → Fin 41, Function.Injective v ∧
        ∀ i : Fin 11, v i ≠ v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 1) ∨
    (∃ v : Fin 11 → Fin 41, Function.Injective v ∧
        ∀ i : Fin 11, v i ≠ v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 2) := by
  let c : Fin 3 → SimpleGraph (Fin 41) := fun col =>
    { Adj := fun u v => u ≠ v ∧ f u v = col
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 41)) c := by
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [top_adj, iSup, SimpleGraph.sSup_adj, Set.mem_range, exists_exists_eq_and, c]
      exact ⟨fun hne => ⟨f u v, hne, rfl⟩, fun ⟨_, hne, _⟩ => hne⟩
    · intro i j hij
      rw [disjoint_iff]
      ext u v
      simp only [inf_adj, bot_adj, iff_false, not_and, c]
      rintro ⟨_, h1⟩ _ h2
      exact hij (h1.symm.trans h2)
  rcases r_c5_c11_c11_upper_41 c hcol with h0 | h1 | h2
  · exact Or.inl (raw_cycle_of_copy (by decide) hsym h0)
  · exact Or.inr (Or.inl (raw_cycle_of_copy (by decide) hsym h1))
  · exact Or.inr (Or.inr (raw_cycle_of_copy (by decide) hsym h2))

#print axioms r_c5_c9_c9_upper_33
#print axioms r_c5_c9_c9_eq_33
#print axioms raw_r_c5_c9_c9_upper_33
#print axioms r_c5_c11_c11_upper_41
#print axioms r_c5_c11_c11_eq_41
#print axioms raw_r_c5_c11_c11_upper_41

end OffDiagOdd
