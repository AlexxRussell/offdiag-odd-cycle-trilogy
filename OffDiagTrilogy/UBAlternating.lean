module

public import OffDiagTrilogy.UniversalStability3k1

@[expose] public section

/-!
# Distinct columns for an alternating path

Each slot joins two consecutive rows by a column. Two small end slots
are allowed. A lower bound for the full union is needed only at maximum
length.
-/

namespace UniformBridge.HallPaths

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {R : SimpleGraph V} {A U : Finset V} {j k : ℕ}

/-- Columns missed by a row. -/
noncomputable def miss (R : SimpleGraph V) (A : Finset V) (x : V) : Finset V :=
  A.filter fun z => ¬ R.Adj x z

/-- Available columns between two rows. -/
noncomputable def slot (R : SimpleGraph V) (A : Finset V) (x y : V) : Finset V :=
  A \ (miss R A x ∪ miss R A y)

lemma mem_slot {x y z : V} (h : z ∈ slot R A x y) :
    z ∈ A ∧ R.Adj x z ∧ R.Adj y z := by
  obtain ⟨hz, hn⟩ := mem_sdiff.mp h
  refine ⟨hz, ?_, ?_⟩
  · by_contra e
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hz, e⟩))
  · by_contra e
    exact hn (mem_union_right _ (mem_filter.mpr ⟨hz, e⟩))

/-- At most two indices are ends, so a subfamily of size at least three
contains a middle slot. Only the full family at `j = k` can exceed `k - 1`. -/
theorem slot_hall (hj : 2 ≤ j) (hjk : j ≤ k) (s : Fin j → Finset V)
    (hsmall : ∀ i, 2 ≤ (s i).card)
    (hmid : ∀ i : Fin j, 0 < i.val → i.val + 1 < j → k - 1 ≤ (s i).card)
    (hfull : j = k → k ≤ (univ.biUnion s).card) :
    ∃ f : Fin j → V, Function.Injective f ∧ ∀ i, f i ∈ s i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' s).mp
  intro S
  have lower (i : Fin j) (hi : i ∈ S) : (s i).card ≤ (S.biUnion s).card :=
    card_le_card (fun z hz => mem_biUnion.mpr ⟨i, hi, hz⟩)
  by_cases htwo : S.card ≤ 2
  · by_cases hpos : 0 < S.card
    · obtain ⟨i, hi⟩ := card_pos.mp hpos
      exact htwo.trans ((hsmall i).trans (lower i hi))
    · omega
  by_cases hproper : S.card ≤ k - 1
  · have hex : ∃ i ∈ S, 0 < i.val ∧ i.val + 1 < j := by
      by_contra h
      let a : Fin j := ⟨0, by omega⟩
      let b : Fin j := ⟨j - 1, by omega⟩
      have sub : S ⊆ {a, b} := by
        intro i hi
        have hn : ¬ (0 < i.val ∧ i.val + 1 < j) := fun hm => h ⟨i, hi, hm⟩
        rw [mem_insert, mem_singleton]
        by_cases h0 : i.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (show i.val = j - 1 by omega))
      have hc := (card_le_card sub).trans (card_insert_le a {b})
      rw [card_singleton] at hc
      exact htwo hc
    obtain ⟨i, hi, h₁, h₂⟩ := hex
    exact hproper.trans ((hmid i h₁ h₂).trans (lower i hi))
  have hsize : (univ : Finset (Fin j)).card = j := by simp
  have hle := card_le_card (subset_univ S)
  have heq : S = univ := eq_of_subset_of_card_le (subset_univ S) (by omega)
  exact (show S.card ≤ k by omega).trans (by rw [heq]; exact hfull (by omega))

/-- Interleave rows with distinct common neighbors. Even and odd positions
cannot collide since the two sides are disjoint. -/
theorem interleave (hd : Disjoint A U) (r : ℕ → V)
    (hr : ∀ i, i ≤ j → r i ∈ U)
    (hri : ∀ i l, i ≤ j → l ≤ j → r i = r l → i = l)
    (f : Fin j → V) (hfi : Function.Injective f)
    (hf : ∀ i : Fin j, f i ∈ slot R A (r i.val) (r (i.val + 1))) :
    C11Stability.CorePath.Segment R (A ∪ U) (2 * j + 1) (r 0) (r j) := by
  let c (i : ℕ) := if h : i < j then f ⟨i, h⟩ else r 0
  have hc (i : ℕ) (hi : i < j) :
      c i ∈ A ∧ R.Adj (r i) (c i) ∧ R.Adj (r (i + 1)) (c i) := by
    simp only [c, dif_pos hi]
    exact mem_slot (hf ⟨i, hi⟩)
  have hci (i l : ℕ) (hi : i < j) (hl : l < j) (e : c i = c l) : i = l := by
    simp only [c, dif_pos hi, dif_pos hl] at e
    exact congrArg Fin.val (hfi e)
  have hne (i l : ℕ) (hi : i ≤ j) (hl : l < j) : r i ≠ c l := by
    intro e
    exact disjoint_left.mp hd (hc l hl).1 (e ▸ hr i hi)
  let p (i : ℕ) := if i % 2 = 0 then r (i / 2) else c (i / 2)
  refine ⟨by omega, p, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [p, show (2 * j + 1 - 1) % 2 = 0 by omega, if_true,
      show (2 * j + 1 - 1) / 2 = j by omega]
  · intro i hi
    dsimp only [p]
    split
    · exact mem_union_right _ (hr _ (by omega))
    · exact mem_union_left _ (hc _ (by omega)).1
  · intro i l hi hl e
    dsimp only [p] at e
    split at e <;> split at e
    · have := hri _ _ (by omega) (by omega) e
      omega
    · exact (hne _ _ (by omega) (by omega) e).elim
    · exact (hne _ _ (by omega) (by omega) e.symm).elim
    · have := hci _ _ (by omega) (by omega) e
      omega
  · intro i hi
    dsimp only [p]
    by_cases he : i % 2 = 0
    · rw [if_pos he, if_neg (show (i + 1) % 2 ≠ 0 by omega),
        show (i + 1) / 2 = i / 2 by omega]
      exact (hc _ (by omega)).2.1
    · rw [if_neg he, if_pos (show (i + 1) % 2 = 0 by omega),
        show (i + 1) / 2 = i / 2 + 1 by omega]
      exact (hc _ (by omega)).2.2.symm


end UniformBridge.HallPaths
