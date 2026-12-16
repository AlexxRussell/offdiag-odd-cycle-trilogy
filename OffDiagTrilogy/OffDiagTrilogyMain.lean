module

public import Mathlib
public import OffDiagTrilogy.OffDiagDefs
public import OffDiagTrilogy.CertifiedCeilings
public import OffDiagTrilogy.AsymmetricBridgeC5
public import OffDiagTrilogy.C5FreeCeiling
public import OffDiagTrilogy.C7FreeCeiling25
public import OffDiagTrilogy.R599AndR51111Main

@[expose] public section

/-!
# End-to-End Stock Lean `4.33.1` Proof of the Off-Diagonal Odd-Cycle Ramsey Trilogy:
- `R(C_5, C_7, C_7) = 25` (explicit Radziszowski DS1 Rev. 18 Table XII blank; 100% computer-free)
- `R(C_5, C_9, C_9) = 33`
- `R(C_5, C_{11}, C_{11}) = 41`

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace OffDiagOdd

open SimpleGraph Finset

private lemma cov_of_isEdgeColouring_25 {c : Fin 3 → SimpleGraph (Fin 25)}
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 25)) c) :
    ∀ u v : Fin 25, u ≠ v → ∃ i : Fin 3, (c i).Adj u v := by
  intro u v hne
  have htop : (⊤ : SimpleGraph (Fin 25)).Adj u v := hne
  rw [hcol.1] at htop
  simpa [iSup, SimpleGraph.sSup_adj] using htop

private lemma disj_of_isEdgeColouring_25 {c : Fin 3 → SimpleGraph (Fin 25)}
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 25)) c) :
    ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 25, ¬ ((c i).Adj u v ∧ (c j).Adj u v) := by
  intro i j hij u v ⟨h1, h2⟩
  have hbot : (c i ⊓ c j).Adj u v := ⟨h1, h2⟩
  rw [disjoint_iff.mp (hcol.2 i j hij)] at hbot
  exact hbot

/-- **Upper Bound on `K_{25}`:** Every 3-edge-coloring of `K_{25}` contains a `C_5` in color 0,
    a `C_7` in color 1, or a `C_7` in color 2 (`91 + 104 + 104 = 299 < 300`). -/
theorem r_c5_c7_c7_upper_25
    (c : Fin 3 → SimpleGraph (Fin 25))
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 25)) c) :
    (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 7 ⊑ c 1) ∨ (cycleGraph 7 ⊑ c 2) := by
  classical
  by_contra hno
  have h0 : ¬ (cycleGraph 5 ⊑ c 0) := fun h => hno (Or.inl h)
  have h1 : ¬ (cycleGraph 7 ⊑ c 1) := fun h => hno (Or.inr (Or.inl h))
  have h2 : ¬ (cycleGraph 7 ⊑ c 2) := fun h => hno (Or.inr (Or.inr h))
  obtain ⟨ha0, ha1, ha2⟩ := asymmetric_bridge_c5_3 c
    (cov_of_isEdgeColouring_25 hcol) (disj_of_isEdgeColouring_25 hcol) h0 h1 h2
  have he0 : (c 0).edgeFinset.card ≤ 91 := c5_free_edge_le_91_of_25_9 (c 0) h0 ha0
  have he1 : (c 1).edgeFinset.card ≤ 104 := c7_free_edge_le_104 (c 1) h1 ha1
  have he2 : (c 2).edgeFinset.card ≤ 104 := c7_free_edge_le_104 (c 2) h2 ha2
  have hsum := edge_sum_eq_choose c hcol
  omega

/-- **UNCONDITIONAL FLAGSHIP THEOREM (`R(C_5, C_7, C_7) = 25`):** -/
theorem r_c5_c7_c7_eq_25 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 7) (cycleGraph 7) = 25 :=
  offdiag_odd_ramsey_eq_of_upper 3 2 3 (by decide) (by decide) (by decide) r_c5_c7_c7_upper_25

/-- Helper: convert `cycleGraph L ⊑ G` into an explicit injective `Fin L → Fin 25` cycle. -/
private lemma raw_cycle_of_copy_25 {L : ℕ} (hL : 3 ≤ L) {f : Fin 25 → Fin 25 → Fin 3}
    {col : Fin 3} (hsym : ∀ u v, f u v = f v u)
    (hcopy : cycleGraph L ⊑
      ({ Adj := fun u v => u ≠ v ∧ f u v = col
         symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
         loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph (Fin 25))) :
    ∃ v : Fin L → Fin 25, Function.Injective v ∧
      ∀ i : Fin L, v i ≠ v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∧
        f (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = col := by
  obtain ⟨φ⟩ := hcopy
  refine ⟨fun i => φ i, fun x y h => φ.injective h, fun i => ?_⟩
  have hstep := cycleGraph_adj_mod hL i.val
  have hi : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hi] at hstep
  exact φ.toHom.map_rel hstep

/-- **Definition-Free Raw Upper Bound (`K_{25} → (C_5, C_7, C_7)`):** -/
theorem raw_r_c5_c7_c7_upper_25
    (f : Fin 25 → Fin 25 → Fin 3) (hsym : ∀ u v, f u v = f v u) :
    (∃ v : Fin 5 → Fin 25, Function.Injective v ∧
        ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∨
    (∃ v : Fin 7 → Fin 25, Function.Injective v ∧
        ∀ i : Fin 7, v i ≠ v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 1) ∨
    (∃ v : Fin 7 → Fin 25, Function.Injective v ∧
        ∀ i : Fin 7, v i ≠ v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ∧
          f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 2) := by
  let c : Fin 3 → SimpleGraph (Fin 25) := fun col =>
    { Adj := fun u v => u ≠ v ∧ f u v = col
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin 25)) c := by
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
  rcases r_c5_c7_c7_upper_25 c hcol with h0 | h1 | h2
  · exact Or.inl (raw_cycle_of_copy_25 (by decide) hsym h0)
  · exact Or.inr (Or.inl (raw_cycle_of_copy_25 (by decide) hsym h1))
  · exact Or.inr (Or.inr (raw_cycle_of_copy_25 (by decide) hsym h2))


end OffDiagOdd
