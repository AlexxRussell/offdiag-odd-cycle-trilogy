module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Off-Diagonal Odd-Cycle Three-Colour Ramsey Trilogy

This module states the three exact off-diagonal three-colour Ramsey evaluations:

1. `R(C_5, C_7, C_7) = 25` (settling an open entry in Radziszowski's Dynamic Survey DS1 Rev. 18, Table XII)
2. `R(C_5, C_9, C_9) = 33`
3. `R(C_5, C_11, C_11) = 41`

Each result is stated both via `OffDiagOdd.offDiagRamsey3` (using `Mathlib`'s `SimpleGraph.cycleGraph`)
and via definition-free upper and lower bounds on symmetric colourings `f : Fin N → Fin N → Fin 3`.
-/

namespace OffDiagOdd

open SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` partitions the edges of `H`:
the colour classes cover `H` and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- Three-colour off-diagonal Ramsey number `R(G_0, G_1, G_2)`: the least `N` such that every
3-edge-colouring of `K_N` contains a copy of `G_0` in colour 0, `G_1` in colour 1, or `G_2` in colour 2. -/
noncomputable def offDiagRamsey3 {V₀ V₁ V₂ : Type*}
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c →
    (G₀ ⊑ c 0) ∨ (G₁ ⊑ c 1) ∨ (G₂ ⊑ c 2)}

theorem trilogy_r_c5_c7_c7_eq_25 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 7) (cycleGraph 7) = 25 := by
  sorry

theorem trilogy_r_c5_c9_c9_eq_33 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 9) (cycleGraph 9) = 33 := by
  sorry

theorem trilogy_r_c5_c11_c11_eq_41 :
    offDiagRamsey3 (cycleGraph 5) (cycleGraph 11) (cycleGraph 11) = 41 := by
  sorry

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
            f (v i) (v ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = 2) := by
  sorry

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
  sorry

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
            f (v i) (v ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) = 2) := by
  sorry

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
  sorry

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
            f (v i) (v ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩) = 2) := by
  sorry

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
  sorry

end OffDiagOdd
