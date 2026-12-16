module

public import OffDiagTrilogy.UBAlternating

@[expose] public section

/-!
# Dense alternating paths

The endpoints may each miss one more column than a helper. A single
transposition of the first three helpers suffices for the full Hall bound.
-/

namespace UniformBridge.HallPaths

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {R : SimpleGraph V} {A U H : Finset V} {u v : V} {j k d : ℕ}

lemma slot_bound (R : SimpleGraph V) (A : Finset V) (x y : V) :
    A.card ≤ (slot R A x y).card + (miss R A x).card + (miss R A y).card := by
  have := le_card_sdiff (miss R A x ∪ miss R A y) A
  have := card_union_le (miss R A x) (miss R A y)
  unfold slot
  omega

/-- The two slots through `y` exclude at most the omissions of `y` and
the intersection of the omissions of `x` and `z`. If this intersection
has size `d`, put `x` and `z` next to each other instead. -/
theorem three_helpers (hd : 1 ≤ d) (hA : k + 2 * d - 1 ≤ A.card) (x y z : V)
    (hx : (miss R A x).card ≤ d) (hy : (miss R A y).card ≤ d)
    (hz : (miss R A z).card ≤ d) :
    k ≤ (slot R A x y ∪ slot R A y z).card ∨
    k ≤ (slot R A x z ∪ slot R A z y).card := by
  let I := miss R A x ∩ miss R A z
  by_cases h : I.card < d
  · left
    have sub : A \ (miss R A y ∪ I) ⊆ slot R A x y ∪ slot R A y z := by
      intro a ha
      obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
      have ny : a ∉ miss R A y := fun e => hn (mem_union_left _ e)
      by_cases ex : a ∈ miss R A x
      · have nz : a ∉ miss R A z :=
          fun e => hn (mem_union_right _ (mem_inter.mpr ⟨ex, e⟩))
        exact mem_union_right _ (mem_sdiff.mpr ⟨ha, by simp [ny, nz]⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, by simp [ex, ny]⟩)
    have := (le_card_sdiff (miss R A y ∪ I) A).trans (card_le_card sub)
    have := card_union_le (miss R A y) I
    omega
  · right
    have ex : I = miss R A x := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ez : I = miss R A z := eq_of_subset_of_card_le inter_subset_right (by omega)
    have e : miss R A z = miss R A x := ez.symm.trans ex
    apply le_trans _ (card_le_card (subset_union_left (s₂ := slot R A z y)))
    unfold slot
    rw [e, union_idempotent]
    have := le_card_sdiff (miss R A x) A
    omega

/-- Choose `k - 1` helpers once. Every shorter path uses a prefix. -/
theorem order_helpers (hk : 4 ≤ k) (hd : 1 ≤ d) (hA : k + 2 * d - 1 ≤ A.card)
    (hH : k - 1 ≤ H.card) (hm : ∀ x ∈ H, (miss R A x).card ≤ d) (w : V) :
    ∃ f : ℕ → V, (∀ i, i < k - 1 → f i ∈ H) ∧
      (∀ i l, i < k - 1 → l < k - 1 → f i = f l → i = l) ∧
      k ≤ (slot R A (f 0) (f 1) ∪ slot R A (f 1) (f 2)).card := by
  obtain ⟨f, hf, hi⟩ := C11Stability.pick_vertices hH w
  rcases three_helpers hd hA (f 0) (f 1) (f 2)
      (hm _ (hf 0 (by omega))) (hm _ (hf 1 (by omega))) (hm _ (hf 2 (by omega))) with h | h
  · exact ⟨f, hf, hi, h⟩
  · let σ := Equiv.swap (1 : ℕ) 2
    have hσ (i : ℕ) (h : i < k - 1) : σ i < k - 1 := by
      by_cases e : i = 1
      · rw [e, show σ 1 = 2 from Equiv.swap_apply_left _ _]
        omega
      by_cases e' : i = 2
      · rw [e', show σ 2 = 1 from Equiv.swap_apply_right _ _]
        omega
      rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne e e']
      exact h
    refine ⟨fun i => f (σ i), fun i t => hf _ (hσ i t),
      fun i l ti tl e => σ.injective (hi _ _ (hσ i ti) (hσ l tl) e), ?_⟩
    have e0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    dsimp only
    rw [e0, show σ 1 = 2 from Equiv.swap_apply_left _ _,
      show σ 2 = 1 from Equiv.swap_apply_right _ _]
    exact h

/-- If the helper rows miss at most `d` columns and the endpoints at most
`d + 1`, then `k + 2*d - 1` columns suffice for every requested length. -/
theorem dense_path (hk : 4 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (hd : 1 ≤ d) (hA : k + 2 * d - 1 ≤ A.card) (hdis : Disjoint A U)
    (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (hsub : H ⊆ U) (huH : u ∉ H) (hvH : v ∉ H) (hH : k - 1 ≤ H.card)
    (hu' : (miss R A u).card ≤ d + 1) (hv' : (miss R A v).card ≤ d + 1)
    (hm : ∀ x ∈ H, (miss R A x).card ≤ d) :
    ∃ K ⊆ H, K.card = j - 1 ∧
      C11Stability.CorePath.Segment R (A ∪ insert u (insert v K)) (2 * j + 1) u v := by
  obtain ⟨f, hf, hi, hpair⟩ := order_helpers hk hd hA hH hm u
  let r (i : ℕ) := if i = 0 then u else if i = j then v else f (i - 1)
  have r0 : r 0 = u := by simp [r]
  have rj : r j = v := by simp [r, show j ≠ 0 by omega]
  have rm (i : ℕ) (a : 0 < i) (b : i < j) : r i = f (i - 1) := by
    simp [r, a.ne', b.ne]
  have rh (i : ℕ) (a : 0 < i) (b : i < j) : r i ∈ H := by
    rw [rm i a b]
    exact hf _ (by omega)
  let K := (range (j - 1)).image f
  have hK : K ⊆ H := by
    intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    have := mem_range.mp h
    exact hf i (by omega)
  have hcard : K.card = j - 1 := by
    have inj : Set.InjOn f ↑(range (j - 1)) := by
      intro i ti l tl
      have := mem_range.mp ti
      have := mem_range.mp tl
      exact hi i l (by omega) (by omega)
    exact (card_image_of_injOn inj).trans (card_range _)
  refine ⟨K, hK, hcard, ?_⟩
  have hrows : insert u (insert v K) ⊆ U := insert_subset hu (insert_subset hv (hK.trans hsub))
  have hr (i : ℕ) (h : i ≤ j) : r i ∈ insert u (insert v K) := by
    by_cases a : i = 0
    · rw [a, r0]
      exact mem_insert_self _ _
    by_cases b : i = j
    · rw [b, rj]
      exact mem_insert_of_mem (mem_insert_self _ _)
    rw [rm i (by omega) (by omega)]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f (mem_range.mpr (by omega))))
  have hri (i l : ℕ) (a : i ≤ j) (b : l ≤ j) (e : r i = r l) : i = l := by
    have notU (t : ℕ) (t0 : t ≠ 0) (tj : t ≠ j) (tb : t ≤ j) : u ≠ f (t - 1) :=
      fun eq => huH (eq.symm ▸ hf (t - 1) (by omega))
    have notV (t : ℕ) (t0 : t ≠ 0) (tj : t ≠ j) (tb : t ≤ j) : v ≠ f (t - 1) :=
      fun eq => hvH (eq.symm ▸ hf (t - 1) (by omega))
    dsimp only [r] at e
    split at e
    · split at e
      · omega
      split at e
      · exact (hne e).elim
      · exact (notU l ‹l ≠ 0› ‹l ≠ j› b e).elim
    split at e
    · split at e
      · exact (hne e.symm).elim
      split at e
      · omega
      · exact (notV l ‹l ≠ 0› ‹l ≠ j› b e).elim
    split at e
    · exact (notU i ‹i ≠ 0› ‹i ≠ j› a e.symm).elim
    split at e
    · exact (notV i ‹i ≠ 0› ‹i ≠ j› a e.symm).elim
    have := hi _ _ (by omega) (by omega) e
    omega
  let s (i : Fin j) := slot R A (r i.val) (r (i.val + 1))
  have hmid (i : Fin j) (a : 0 < i.val) (b : i.val + 1 < j) : k - 1 ≤ (s i).card := by
    have := hm _ (rh i.val a (by omega))
    have := hm _ (rh (i.val + 1) (by omega) b)
    have := slot_bound R A (r i.val) (r (i.val + 1))
    dsimp only [s]
    omega
  have hsmall (i : Fin j) : 2 ≤ (s i).card := by
    by_cases a : i.val = 0
    · have := hm _ (rh 1 (by omega) (by omega))
      have := slot_bound R A u (r 1)
      dsimp only [s]
      rw [a, r0, Nat.zero_add]
      omega
    by_cases b : i.val + 1 = j
    · have := hm _ (rh i.val (by omega) i.isLt)
      have := slot_bound R A (r i.val) v
      dsimp only [s]
      rw [b, rj]
      omega
    exact le_trans (by omega) (hmid i (by omega) (by omega))
  have hfull (e : j = k) : k ≤ (univ.biUnion s).card := by
    have sub (i : ℕ) (a : i < j) :
        slot R A (r i) (r (i + 1)) ⊆ univ.biUnion s :=
      fun z hz => mem_biUnion.mpr ⟨⟨i, a⟩, mem_univ _, hz⟩
    apply le_trans _ (card_le_card (union_subset (sub 1 (by omega)) (sub 2 (by omega))))
    change k ≤ (slot R A (r 1) (r 2) ∪ slot R A (r 2) (r 3)).card
    rw [rm 1 (by omega) (by omega), rm 2 (by omega) (by omega),
      rm 3 (by omega) (by omega)]
    exact hpair
  obtain ⟨c, hci, hc⟩ := slot_hall hj hjk s hsmall hmid hfull
  have path := interleave (hdis.mono_right hrows) r hr hri c hci hc
  rwa [r0, rj] at path


end UniformBridge.HallPaths
