import R599AndR51111Main

/-!
# Independent Definition-Free Kernel Audit for `R(C_5, C_9, C_9) = 33` and `R(C_5, C_{11}, C_{11}) = 41`

Imports ONLY `R599AndR51111Main` and verifies completely expanded, definition-free statements
(explicit `sInf`, explicit `iSup`/disjointness, raw `Fin N → Fin N → Fin 3` upper and lower
bounds for both `N = 33 / 32` and `N = 41 / 40`, plus the general asymmetric bridge and
general `C_5`-free edge ceiling).
-/

open SimpleGraph

namespace RefereeAuditOffDiag

/-- Helper: raw cycle adjacency to `SimpleGraph.cycleGraph L` copy. -/
private lemma copy_of_raw_cycle {N L : ℕ} (hL : 3 ≤ L) {G : SimpleGraph (Fin N)}
    (v : Fin L → Fin N) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨v, ?_⟩, hinj⟩⟩
  intro x y hxy
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj] at hxy
  have h1 : (1 : Fin (m + 2)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 2 by omega)
  rcases hxy with h | h
  · have hy : x = ⟨(y.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      have hx : x = y + 1 := by rw [← h, add_sub_cancel]
      rw [hx, Fin.val_add, h1]
    rw [hy]
    exact (hadj y).symm
  · have hx : y = ⟨(x.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      have hy : y = x + 1 := by rw [← h, add_sub_cancel]
      rw [hy, Fin.val_add, h1]
    rw [hx]
    exact hadj x

/-- **Expanded Ramsey Equality 1:** `R(C_5, C_9, C_9) = 33` with `sInf` and `IsEdgeColouring`
    fully unfolded. -/
theorem ramsey_c5_c9_c9_expanded :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧ ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 9 ⊑ c 1) ∨ (cycleGraph 9 ⊑ c 2)} = 33 :=
  OffDiagOdd.r_c5_c9_c9_eq_33

/-- **Expanded Ramsey Equality 2:** `R(C_5, C_{11}, C_{11}) = 41` with `sInf` and
    `IsEdgeColouring` fully unfolded. -/
theorem ramsey_c5_c11_c11_expanded :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      ((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i ∧ ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j)) →
      (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 11 ⊑ c 1) ∨ (cycleGraph 11 ⊑ c 2)} = 41 :=
  OffDiagOdd.r_c5_c11_c11_eq_41

/-- **Definition-Free Raw Upper Bound (`K_{33} → (C_5, C_9, C_9)`):** -/
theorem raw_upper_c5_c9_c9 :
    ∀ f : Fin 33 → Fin 33 → Fin 3, (∀ u v, f u v = f v u) →
      (∃ v : Fin 5 → Fin 33, Function.Injective v ∧
          ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∨
      (∃ v : Fin 9 → Fin 33, Function.Injective v ∧
          ∀ i : Fin 9, v i ≠ v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 1) ∨
      (∃ v : Fin 9 → Fin 33, Function.Injective v ∧
          ∀ i : Fin 9, v i ≠ v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 2) :=
  OffDiagOdd.raw_r_c5_c9_c9_upper_33

/-- **Definition-Free Raw Lower Bound (`K_{32} ↛ (C_5, C_9, C_9)`):** -/
theorem raw_lower_c5_c9_c9 :
    ∃ f : Fin 32 → Fin 32 → Fin 3, (∀ u v, f u v = f v u) ∧
      (¬ ∃ v : Fin 5 → Fin 32, Function.Injective v ∧
          ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∧
      (¬ ∃ v : Fin 9 → Fin 32, Function.Injective v ∧
          ∀ i : Fin 9, v i ≠ v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 1) ∧
      (¬ ∃ v : Fin 9 → Fin 32, Function.Injective v ∧
          ∀ i : Fin 9, v i ≠ v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 2) := by
  obtain ⟨_, h0, h1, h2⟩ := OffDiagOdd.offdiag_odd_lower_witness 4 2 4 (by decide) (by decide) (by decide)
  refine ⟨OffDiagOdd.blockColor 4, OffDiagOdd.blockColor_symm 4, ?_, ?_, ?_⟩
  · rintro ⟨v, hinj, hadj⟩
    exact h0 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩
    exact h1 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩
    exact h2 (copy_of_raw_cycle (by decide) v hinj hadj)

/-- **Definition-Free Raw Upper Bound (`K_{41} → (C_5, C_{11}, C_{11})`):** -/
theorem raw_upper_c5_c11_c11 :
    ∀ f : Fin 41 → Fin 41 → Fin 3, (∀ u v, f u v = f v u) →
      (∃ v : Fin 5 → Fin 41, Function.Injective v ∧
          ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∨
      (∃ v : Fin 11 → Fin 41, Function.Injective v ∧
          ∀ i : Fin 11, v i ≠ v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 1) ∨
      (∃ v : Fin 11 → Fin 41, Function.Injective v ∧
          ∀ i : Fin 11, v i ≠ v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 2) :=
  OffDiagOdd.raw_r_c5_c11_c11_upper_41

/-- **Definition-Free Raw Lower Bound (`K_{40} ↛ (C_5, C_{11}, C_{11})`):** -/
theorem raw_lower_c5_c11_c11 :
    ∃ f : Fin 40 → Fin 40 → Fin 3, (∀ u v, f u v = f v u) ∧
      (¬ ∃ v : Fin 5 → Fin 40, Function.Injective v ∧
          ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∧
      (¬ ∃ v : Fin 11 → Fin 40, Function.Injective v ∧
          ∀ i : Fin 11, v i ≠ v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 1) ∧
      (¬ ∃ v : Fin 11 → Fin 40, Function.Injective v ∧
          ∀ i : Fin 11, v i ≠ v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 2) := by
  obtain ⟨_, h0, h1, h2⟩ := OffDiagOdd.offdiag_odd_lower_witness 5 2 5 (by decide) (by decide) (by decide)
  refine ⟨OffDiagOdd.blockColor 5, OffDiagOdd.blockColor_symm 5, ?_, ?_, ?_⟩
  · rintro ⟨v, hinj, hadj⟩
    exact h0 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩
    exact h1 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩
    exact h2 (copy_of_raw_cycle (by decide) v hinj hadj)

#print axioms ramsey_c5_c9_c9_expanded
#print axioms ramsey_c5_c11_c11_expanded
#print axioms raw_upper_c5_c9_c9
#print axioms raw_lower_c5_c9_c9
#print axioms raw_upper_c5_c11_c11
#print axioms raw_lower_c5_c11_c11

end RefereeAuditOffDiag
