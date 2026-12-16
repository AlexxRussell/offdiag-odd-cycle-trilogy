module

public import OffDiagTrilogy.UBHallCore

@[expose] public section

/-!
# Lemma 5. Alternating paths for ordinary and balanced helper pools

Delete one column of each prescribed pair, except for one pair in the
ordinary case. For either hypothesis this leaves a dense instance with
one or two omissions per helper. Counting only the number of deletions
makes the argument independent of pairwise disjointness.
-/

namespace UniformBridge

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {R B G : SimpleGraph V} {A U H : Finset V}
  {T : Finset (Finset V)} {u v : V} {k j : ℕ}

namespace HallPaths

/-- Deleting a chosen member of each pair costs at most one column per
pair, even when some choices coincide. -/
theorem thin_pairs (A : Finset V) (hT : ∀ D ∈ T, D.card = 2) :
    ∃ C ⊆ A, A.card ≤ C.card + T.card ∧ ∀ D ∈ T, (C ∩ D).card ≤ 1 := by
  have hn (D : ↥T) : D.val.Nonempty := card_pos.mp (by rw [hT _ D.property]; decide)
  let f (D : ↥T) := Classical.choose (hn D)
  let X := T.attach.image f
  have hx : X.card ≤ T.card := by
    exact card_image_le.trans (le_of_eq card_attach)
  refine ⟨A \ X, sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff X A
    omega
  intro D hD
  have hd : f ⟨D, hD⟩ ∈ D := Classical.choose_spec (hn ⟨D, hD⟩)
  have he : f ⟨D, hD⟩ ∈ X := mem_image_of_mem f (mem_attach _ _)
  have sub : (A \ X) ∩ D ⊆ D.erase (f ⟨D, hD⟩) := by
    intro z hz
    obtain ⟨h, hz⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp h).2 (e.symm ▸ he), hz⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem hd, hT _ hD]

/-- Bound the missed columns on any restriction of the anchor. -/
lemma miss_count {C : Finset V} (hC : C ⊆ A)
    (hcov : ∀ x ∈ U, ∀ z ∈ A, R.Adj x z ∨ B.Adj x z ∨ G.Adj x z)
    (x : V) (hx : x ∈ U) :
    (miss R C x).card ≤ (A.filter (B.Adj x)).card + (C ∩ A.filter (G.Adj x)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨hc, nr⟩ := mem_filter.mp hz
  have ha := hC hc
  rcases (hcov x hx z ha).resolve_left nr with hb | hg
  · exact mem_union_left _ (mem_filter.mpr ⟨ha, hb⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨hc, mem_filter.mpr ⟨ha, hg⟩⟩)

lemma thin_bound {C D : Finset V} (hthin : ∀ E ∈ T, (C ∩ E).card ≤ 1)
    (hD : D.card ≤ 1 ∨ D ∈ T) : (C ∩ D).card ≤ 1 := by
  rcases hD with h | h
  · exact (card_le_card inter_subset_right).trans h
  · exact hthin _ h

/-- If there are any pairs, reserve one. With none, the empty set plays
the same role and all columns are available. -/
lemma reserve_pair (hT : ∀ D ∈ T, D.card = 2)
    (hw : k + 3 ≤ A.card ∧ k + 2 + T.card ≤ A.card) :
    ∃ D : Finset V, D.card ≤ 2 ∧ k + 3 + (T.erase D).card ≤ A.card := by
  rcases T.eq_empty_or_nonempty with e | ⟨D, hD⟩
  · exact ⟨∅, by simp, by simpa [e] using hw.1⟩
  · refine ⟨D, (hT _ hD).le, ?_⟩
    rw [card_erase_of_mem hD]
    have := card_pos.mpr (show T.Nonempty from ⟨D, hD⟩)
    omega

/-- Both width hypotheses yield the same dense problem. The ordinary case
splits the helpers according to whether their green neighborhood is the
reserved set. In the balanced case every pair is thinned. -/
theorem reduce_columns (hHU : H ⊆ U) (hH : 2 * (k - 1) ≤ H.card)
    (hcov : ∀ x ∈ U, ∀ z ∈ A, R.Adj x z ∨ B.Adj x z ∨ G.Adj x z)
    (hT : ∀ D ∈ T, D.card = 2)
    (hrow : ∀ x ∈ U, (A.filter (B.Adj x)).card ≤ 1 ∧
      ((A.filter (G.Adj x)).card ≤ 1 ∨ A.filter (G.Adj x) ∈ T))
    (hw : (k + 3 ≤ A.card ∧ k + 2 + T.card ≤ A.card) ∨
      (k + 2 ≤ A.card ∧ k + 1 + T.card ≤ A.card ∧
        ∀ x ∈ H, (A.filter (B.Adj x)).card = 0 ∨ (A.filter (G.Adj x)).card = 0)) :
    ∃ C ⊆ A, ∃ F ⊆ H, ∃ d : ℕ, 1 ≤ d ∧ k + 2 * d - 1 ≤ C.card ∧
      k - 1 ≤ F.card ∧ (∀ x ∈ U, (miss R C x).card ≤ d + 1) ∧
      (∀ x ∈ F, (miss R C x).card ≤ d) := by
  rcases hw with ho | ⟨_, hw, hgood⟩
  · obtain ⟨D, hD, hw⟩ := reserve_pair hT ho
    obtain ⟨C, hCA, hsize, hthin⟩ := thin_pairs A (T := T.erase D)
      (fun E hE => hT E (mem_of_mem_erase hE))
    have width : k + 3 ≤ C.card := by omega
    let p (x : V) := A.filter (G.Adj x) = D
    have other (x : V) (hx : x ∈ U) (h : ¬ p x) :
        (C ∩ A.filter (G.Adj x)).card ≤ 1 :=
      thin_bound hthin ((hrow x hx).2.imp_right (fun e => mem_erase.mpr ⟨h, e⟩))
    by_cases hmany : k - 1 ≤ (H.filter p).card
    · have hsub : C \ D ⊆ A := sdiff_subset.trans hCA
      have width' := le_card_sdiff D C
      have off (x : V) (h : p x) : ((C \ D) ∩ A.filter (G.Adj x)).card = 0 := by
        rw [show A.filter (G.Adj x) = D from h, sdiff_inter_self, card_empty]
      refine ⟨C \ D, hsub, H.filter p, filter_subset _ _, 1, le_rfl, by omega, hmany, ?_, ?_⟩
      · intro x hx
        have hb := (hrow x hx).1
        have := miss_count hsub hcov x hx
        by_cases h : p x
        · have := off x h
          omega
        · have sub : (C \ D) ∩ A.filter (G.Adj x) ⊆ C ∩ A.filter (G.Adj x) :=
            inter_subset_inter sdiff_subset (Subset.refl _)
          have := (card_le_card sub).trans (other x hx h)
          omega
      · intro x hx
        obtain ⟨h, e⟩ := mem_filter.mp hx
        have := (hrow x (hHU h)).1
        have := miss_count hsub hcov x (hHU h)
        have := off x e
        omega
    · have hcount := card_filter_add_card_filter_not (s := H) p
      refine ⟨C, hCA, H.filter (fun x => ¬ p x), filter_subset _ _, 2, by omega,
        by omega, by omega, ?_, ?_⟩
      · intro x hx
        obtain ⟨hb, hg⟩ := hrow x hx
        have := miss_count hCA hcov x hx
        have hle : (A.filter (G.Adj x)).card ≤ 2 := by
          rcases hg with h | h
          · omega
          · exact (hT _ h).le
        have := (card_le_card (inter_subset_right (s₁ := C))).trans hle
        omega
      · intro x hx
        obtain ⟨h, e⟩ := mem_filter.mp hx
        have := (hrow x (hHU h)).1
        have := miss_count hCA hcov x (hHU h)
        have := other x (hHU h) e
        omega
  · obtain ⟨C, hCA, hsize, hthin⟩ := thin_pairs A hT
    refine ⟨C, hCA, H, Subset.refl _, 1, le_rfl, by omega, by omega, ?_, ?_⟩
    · intro x hx
      obtain ⟨hb, hg⟩ := hrow x hx
      have := miss_count hCA hcov x hx
      have := thin_bound hthin hg
      omega
    · intro x hx
      obtain ⟨hb, hg⟩ := hrow x (hHU hx)
      have := miss_count hCA hcov x (hHU hx)
      have := thin_bound hthin hg
      have := card_le_card (inter_subset_right (s₁ := C) (s₂ := A.filter (G.Adj x)))
      rcases hgood x hx with h | h <;> omega


/-- Record exactly the helper set used by the path. For a length-four
path this is a singleton, which can be excluded from a second pool. -/
theorem path_with_helpers (hk : 4 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (hdis : Disjoint A U) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (hHU : H ⊆ U) (huH : u ∉ H) (hvH : v ∉ H) (hH : 2 * (k - 1) ≤ H.card)
    (hcov : ∀ x ∈ U, ∀ z ∈ A, R.Adj x z ∨ B.Adj x z ∨ G.Adj x z)
    (hT : ∀ D ∈ T, D.card = 2)
    (hrow : ∀ x ∈ U, (A.filter (B.Adj x)).card ≤ 1 ∧
      ((A.filter (G.Adj x)).card ≤ 1 ∨ A.filter (G.Adj x) ∈ T))
    (hw : (k + 3 ≤ A.card ∧ k + 2 + T.card ≤ A.card) ∨
      (k + 2 ≤ A.card ∧ k + 1 + T.card ≤ A.card ∧
        ∀ x ∈ H, (A.filter (B.Adj x)).card = 0 ∨ (A.filter (G.Adj x)).card = 0)) :
    ∃ K ⊆ H, K.card = j - 1 ∧
      C11Stability.CorePath.Segment R (A ∪ insert u (insert v K)) (2 * j + 1) u v := by
  obtain ⟨C, hCA, F, hFH, d, hd, width, hsize, hends, hhelp⟩ :=
    reduce_columns hHU hH hcov hT hrow hw
  obtain ⟨K, hKF, hcard, path⟩ :=
    dense_path hk hj hjk hd width (hdis.mono_left hCA) hu hv hne (hFH.trans hHU)
      (fun h => huH (hFH h)) (fun h => hvH (hFH h)) hsize (hends _ hu) (hends _ hv) hhelp
  exact ⟨K, hKF.trans hFH, hcard, path.mono (union_subset_union hCA (Subset.refl _))⟩


end HallPaths

/-- Lemma 5. Any sufficiently large helper subpool avoiding the two
endpoints gives all even lengths from four through `2 * k`. -/
theorem hall_paths (hk : 4 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (hdis : Disjoint A U) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (hHU : H ⊆ U) (huH : u ∉ H) (hvH : v ∉ H) (hH : 2 * (k - 1) ≤ H.card)
    (hcov : ∀ x ∈ U, ∀ z ∈ A, R.Adj x z ∨ B.Adj x z ∨ G.Adj x z)
    (hT : ∀ D ∈ T, D ⊆ A ∧ D.card = 2)
    (_hpair : ∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E)
    (_hfour : k = 4 → T.card ≤ 1)
    (hrow : ∀ x ∈ U, (A.filter (B.Adj x)).card ≤ 1 ∧
      ((A.filter (G.Adj x)).card ≤ 1 ∨ A.filter (G.Adj x) ∈ T))
    (hw : (k + 3 ≤ A.card ∧ k + 2 + T.card ≤ A.card) ∨
      (k + 2 ≤ A.card ∧ k + 1 + T.card ≤ A.card ∧
        ∀ x ∈ H, (A.filter (B.Adj x)).card = 0 ∨ (A.filter (G.Adj x)).card = 0)) :
    C11Stability.CorePath.Segment R (A ∪ U) (2 * j + 1) u v := by
  obtain ⟨K, hKH, _, path⟩ :=
    HallPaths.path_with_helpers hk hj hjk hdis hu hv hne hHU huH hvH hH hcov
      (fun D hD => (hT D hD).2) hrow hw
  exact path.mono (union_subset_union (Subset.refl _)
    (insert_subset hu (insert_subset hv (hKH.trans hHU))))


end UniformBridge
