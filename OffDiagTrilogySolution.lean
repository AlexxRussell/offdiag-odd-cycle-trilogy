module

public import OffDiagTrilogy.OffDiagTrilogyMain

@[expose] public section

namespace OffDiagOdd

open SimpleGraph

private lemma copy_of_raw_cycle_sol {N L : ℕ} (hL : 3 ≤ L) {G : SimpleGraph (Fin N)}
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

theorem trilogy_r_c5_c7_c7_eq_25 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 7) (cycleGraph 7) = 25 :=
  r_c5_c7_c7_eq_25

theorem trilogy_r_c5_c9_c9_eq_33 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 9) (cycleGraph 9) = 33 :=
  r_c5_c9_c9_eq_33

theorem trilogy_r_c5_c11_c11_eq_41 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 11) (cycleGraph 11) = 41 :=
  r_c5_c11_c11_eq_41

theorem trilogy_raw_upper_c5_c7_c7 :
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
  raw_r_c5_c7_c7_upper_25

theorem trilogy_raw_lower_c5_c7_c7 :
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
  obtain ⟨_, h0, h1, h2⟩ := offdiag_odd_lower_witness 3 2 3 (by decide) (by decide) (by decide)
  refine ⟨blockColor 3, blockColor_symm 3, ?_, ?_, ?_⟩
  · rintro ⟨v, hinj, hadj⟩; exact h0 (copy_of_raw_cycle_sol (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h1 (copy_of_raw_cycle_sol (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h2 (copy_of_raw_cycle_sol (by decide) v hinj hadj)

theorem trilogy_raw_upper_c5_c9_c9 :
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
  raw_r_c5_c9_c9_upper_33

theorem trilogy_raw_lower_c5_c9_c9 :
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
  obtain ⟨_, h0, h1, h2⟩ := offdiag_odd_lower_witness 4 2 4 (by decide) (by decide) (by decide)
  refine ⟨blockColor 4, blockColor_symm 4, ?_, ?_, ?_⟩
  · rintro ⟨v, hinj, hadj⟩; exact h0 (copy_of_raw_cycle_sol (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h1 (copy_of_raw_cycle_sol (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h2 (copy_of_raw_cycle_sol (by decide) v hinj hadj)

theorem trilogy_raw_upper_c5_c11_c11 :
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
  raw_r_c5_c11_c11_upper_41

theorem trilogy_raw_lower_c5_c11_c11 :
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
  obtain ⟨_, h0, h1, h2⟩ := offdiag_odd_lower_witness 5 2 5 (by decide) (by decide) (by decide)
  refine ⟨blockColor 5, blockColor_symm 5, ?_, ?_, ?_⟩
  · rintro ⟨v, hinj, hadj⟩; exact h0 (copy_of_raw_cycle_sol (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h1 (copy_of_raw_cycle_sol (by decide) v hinj hadj)
  · rintro ⟨v, hinj, hadj⟩; exact h2 (copy_of_raw_cycle_sol (by decide) v hinj hadj)

end OffDiagOdd
