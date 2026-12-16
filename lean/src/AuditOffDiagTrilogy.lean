import OffDiagTrilogyMain

/-!
# Independent Definition-Free Kernel Audit for the Complete Off-Diagonal Odd-Cycle Ramsey Trilogy

Imports ONLY `OffDiagTrilogyMain` and verifies completely expanded, explicitly parenthesized,
definition-free statements for ALL THREE Ramsey theorems and ALL shared structural theorems:
1. `R(C_5, C_7, C_7) = 25` (`ramsey_c5_c7_c7_expanded`, `raw_upper_c5_c7_c7`, `raw_lower_c5_c7_c7`)
2. `R(C_5, C_9, C_9) = 33` (`ramsey_c5_c9_c9_expanded`, `raw_upper_c5_c9_c9`, `raw_lower_c5_c9_c9`)
3. `R(C_5, C_{11}, C_{11}) = 41` (`ramsey_c5_c11_c11_expanded`, `raw_upper_c5_c11_c11`, `raw_lower_c5_c11_c11`)
4. General Asymmetric Strong Bridge (`bridge_ge4`, `bridge_3`)
5. General `C_5`-Free Second-Moment Ceiling (`c5_ceiling_general`, `c5_ceiling_25`)
6. `C_7`-Free Second-Moment Ceiling on 25 vertices (`c7_ceiling_25`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

open SimpleGraph

namespace RefereeAuditTrilogy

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

/-- **Expanded Ramsey Equality 1:** `R(C_5, C_7, C_7) = 25`. -/
theorem ramsey_c5_c7_c7_expanded :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      (((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i) ∧ (∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j))) →
      (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 7 ⊑ c 1) ∨ (cycleGraph 7 ⊑ c 2)} = 25 :=
  OffDiagOdd.r_c5_c7_c7_eq_25

/-- **Expanded Ramsey Equality 2:** `R(C_5, C_9, C_9) = 33`. -/
theorem ramsey_c5_c9_c9_expanded :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      (((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i) ∧ (∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j))) →
      (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 9 ⊑ c 1) ∨ (cycleGraph 9 ⊑ c 2)} = 33 :=
  OffDiagOdd.r_c5_c9_c9_eq_33

/-- **Expanded Ramsey Equality 3:** `R(C_5, C_{11}, C_{11}) = 41`. -/
theorem ramsey_c5_c11_c11_expanded :
    sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      (((⊤ : SimpleGraph (Fin N)) = ⨆ i, c i) ∧ (∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j))) →
      (cycleGraph 5 ⊑ c 0) ∨ (cycleGraph 11 ⊑ c 1) ∨ (cycleGraph 11 ⊑ c 2)} = 41 :=
  OffDiagOdd.r_c5_c11_c11_eq_41

/-- **Raw Upper Bound (`K_{25} → (C_5, C_7, C_7)`):** -/
theorem raw_upper_c5_c7_c7 :
    ∀ f : Fin 25 → Fin 25 → Fin 3, (∀ u v, f u v = f v u) →
      (∃ v : Fin 5 → Fin 25, Function.Injective v ∧
          ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∨
      (∃ v : Fin 7 → Fin 25, Function.Injective v ∧
          ∀ i : Fin 7, v i ≠ v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 1) ∨
      (∃ v : Fin 7 → Fin 25, Function.Injective v ∧
          ∀ i : Fin 7, v i ≠ v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 2) :=
  OffDiagOdd.raw_r_c5_c7_c7_upper_25

/-- **Raw Lower Bound (`K_{24} ↛ (C_5, C_7, C_7)`):** -/
theorem raw_lower_c5_c7_c7 :
    ∃ f : Fin 24 → Fin 24 → Fin 3, (∀ u v, f u v = f v u) ∧
      (¬ ∃ v : Fin 5 → Fin 24, Function.Injective v ∧
          ∀ i : Fin 5, v i ≠ v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0) ∧
      (¬ ∃ v : Fin 7 → Fin 24, Function.Injective v ∧
          ∀ i : Fin 7, v i ≠ v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 1) ∧
      (¬ ∃ v : Fin 7 → Fin 24, Function.Injective v ∧
          ∀ i : Fin 7, v i ≠ v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ∧
            f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 2) := by
  obtain ⟨_, h0, h1, h2⟩ := OffDiagOdd.offdiag_odd_lower_witness 3 2 3 (by decide) (by decide) (by decide)
  refine ⟨OffDiagOdd.blockColor 3, OffDiagOdd.blockColor_symm 3, ?_, ?_, ?_⟩
  · rintro ⟨v, hinj, hadj⟩; exact h0 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h1 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h2 (copy_of_raw_cycle (by decide) v hinj hadj)

/-- **Raw Upper Bound (`K_{33} → (C_5, C_9, C_9)`):** -/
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

/-- **Raw Lower Bound (`K_{32} ↛ (C_5, C_9, C_9)`):** -/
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
  · rintro ⟨v, hinj, hadj⟩; exact h0 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h1 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h2 (copy_of_raw_cycle (by decide) v hinj hadj)

/-- **Raw Upper Bound (`K_{41} → (C_5, C_{11}, C_{11})`):** -/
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

/-- **Raw Lower Bound (`K_{40} ↛ (C_5, C_{11}, C_{11})`):** -/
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
  · rintro ⟨v, hinj, hadj⟩; exact h0 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h1 (copy_of_raw_cycle (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h2 (copy_of_raw_cycle (by decide) v hinj hadj)

/-- **Standalone Export of General Asymmetric Bridge (`k ≥ 4`)**: -/
theorem bridge_ge4 (a : ℕ) (ha : 4 ≤ a)
    (c : Fin 3 → SimpleGraph (Fin (8 * a + 1)))
    (hcov : ∀ u v : Fin (8 * a + 1), u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin (8 * a + 1), ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (h0 : ¬ (cycleGraph 5 ⊑ c 0))
    (h1 : ¬ (cycleGraph (2 * a + 1) ⊑ c 1))
    (h2 : ¬ (cycleGraph (2 * a + 1) ⊑ c 2)) :
    ∀ i : Fin 3, ∀ I : Finset (Fin (8 * a + 1)),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (c i).Adj u v) → I.card ≤ 3 * a :=
  OffDiagOdd.asymmetric_bridge_c5_ge4 a ha c hcov hdisj h0 h1 h2

/-- **Standalone Export of Order-25 Asymmetric Bridge (`k = 3`)**: -/
theorem bridge_3
    (c : Fin 3 → SimpleGraph (Fin 25))
    (hcov : ∀ u v : Fin 25, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin 25, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (h0 : ¬ (cycleGraph 5 ⊑ c 0)) (h1 : ¬ (cycleGraph 7 ⊑ c 1)) (h2 : ¬ (cycleGraph 7 ⊑ c 2)) :
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ (c 0).Adj u v) → I.card ≤ 9) ∧
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ (c 1).Adj u v) → I.card ≤ 9) ∧
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ (c 2).Adj u v) → I.card ≤ 9) :=
  OffDiagOdd.asymmetric_bridge_c5_3 c hcov hdisj h0 h1 h2

/-- **Standalone Export of General `C_5`-Free Second-Moment Ceiling (`a ≥ 4`)**: -/
theorem c5_ceiling_general (a : ℕ) (ha : 4 ≤ a)
    (G : SimpleGraph (Fin (8 * a + 1))) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin (8 * a + 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 3 * a) :
    G.edgeFinset.card ≤ (8 * a + 1) * (9 * a * (a - 1) + 2 * (5 - a)) / (6 * a - 3) :=
  OffDiagOdd.c5_free_edge_general a ha G hno halpha

/-- **Standalone Export of Order-25 `C_5`-Free Ceiling (`e ≤ 91`)**: -/
theorem c5_ceiling_25 (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9) :
    G.edgeFinset.card ≤ 91 :=
  OffDiagOdd.c5_free_edge_le_91_of_25_9 G hno halpha

/-- **Standalone Export of Order-25 `C_7`-Free Second-Moment Ceiling (`e ≤ 104`)**: -/
theorem c7_ceiling_25 (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9) :
    G.edgeFinset.card ≤ 104 :=
  OffDiagOdd.c7_free_edge_le_104 G hno halpha

#print axioms ramsey_c5_c7_c7_expanded
#print axioms ramsey_c5_c9_c9_expanded
#print axioms ramsey_c5_c11_c11_expanded
#print axioms raw_upper_c5_c7_c7
#print axioms raw_lower_c5_c7_c7
#print axioms raw_upper_c5_c9_c9
#print axioms raw_lower_c5_c9_c9
#print axioms raw_upper_c5_c11_c11
#print axioms raw_lower_c5_c11_c11
#print axioms bridge_ge4
#print axioms bridge_3
#print axioms c5_ceiling_general
#print axioms c5_ceiling_25
#print axioms c7_ceiling_25

end RefereeAuditTrilogy
