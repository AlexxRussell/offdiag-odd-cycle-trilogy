module

public import OffDiagTrilogy.UBAnchor
public import OffDiagTrilogy.UBDeficitBlue

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace UniformBridge.Reduction

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U W X Y : Finset V} {k m b : ℕ}

lemma Paths.indep (p : Paths R A U k) (hk : 4 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ R) :
    IsIndep R U :=
  fun x hx y hy e => no (cycle_of_edge_path hk e (p k (by omega) le_rfl x hx y hy e.ne))

lemma Paths.long (p : Paths R A U k) (hk : 4 ≤ k) :
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → HasSimplePathIn R (A ∪ U) (2*k-2) x y := by
  rw [show 2*k-2 = 2*(k-1) by omega]
  exact p (k-1) (by omega) (by omega)

lemma Paths.short (p : Paths R A U k) (hk : 4 ≤ k) :
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → HasSimplePathIn R (A ∪ U) (2*k-4) x y := by
  rw [show 2*k-4 = 2*(k-2) by omega]
  exact p (k-2) (by omega) (by omega)

private lemma overlap (hx : X ⊆ J) (hy : Y ⊆ J) :
    X.card + Y.card ≤ J.card + (X ∩ Y).card := by
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter X Y
  omega

/-- Two dense rows share a column. It lies outside the entire support
of the other anchor, as does any row exclusive to the first pool. -/
lemma join_indep (hk : 4 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ R)
    (aq : Disjoint A Q) (aj : Disjoint A J) (qj : Disjoint Q J)
    (uj : U ⊆ J) (wj : W ⊆ J) (i : IsIndep R U) (p : Paths R Q W k)
    (large : J.card < U.card + W.card) (na : 5 ≤ A.card)
    (dense : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) :
    IsIndep R (U ∪ W) := by
  have := overlap uj wj
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (U ∩ W).card by omega)
  obtain ⟨wu, ww⟩ := mem_inter.mp hw
  have iw := p.indep hk no
  refine indep_union i iw ?_
  intro x hx y hy e
  by_cases xw : x ∈ W
  · exact iw x xw y hy e
  by_cases wy : w = y
  · subst y
    exact i x hx w wu e
  have size : 0 < (A.filter (R.Adj x) ∩ A.filter (R.Adj w)).card := by
    have := overlap (filter_subset (R.Adj x) A) (filter_subset (R.Adj w) A)
    have := dense x hx
    have := dense w wu
    omega
  obtain ⟨z, hz⟩ := card_pos.mp size
  obtain ⟨za,xz⟩ := mem_filter.mp (mem_inter.mp hz).1
  have wz := (mem_filter.mp (mem_inter.mp hz).2).2
  have outx : x ∉ Q ∪ W := fun h =>
    (mem_union.mp h).elim (disjoint_left.mp qj.symm (uj hx)) xw
  have outz := disjoint_left.mp (disjoint_union_right.mpr ⟨aq, aj.mono_right wj⟩) za
  exact no (cycle_of_ext2_path hk (p.long hk w ww y hy wy) outx outz e.symm xz wz.symm)

/-- For a full first clique and loss at most one on the other side, the
two pools intersect and cover all but at most b vertices of J. -/
lemma double_anchor (trim : Trim V k) (hall : Hall V k) (hk : 4 ≤ k)
    (f : Frame R B G k m P Q J) (np : P.card = 2*k) (nq : Q.card + b = 2*k)
    (hb : b ≤ 1) (ap : A ⊆ P) (na : P.card ≤ A.card + 1)
    (yj : Y ⊆ J) (ny : Y.card ≤ P.card)
    (sep : Disjoint Y (heavy B Q J)) (nx : (heavy B Q J).card ≤ 2*k)
    (uy : U ⊆ J \ Y) (nu : (J \ Y).card ≤ U.card)
    (iu : IsIndep R U) (dense : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) : False := by
  let X := heavy B Q J
  have xj : X ⊆ J := filter_subset _ _
  change X.card ≤ 2*k at nx
  have := f.size
  have := f.total
  have := card_sdiff_add_card_eq_card xj
  have := card_sdiff_add_card_eq_card yj
  obtain ⟨W, wx, loss, paths, _⟩ :=
    anchor trim hall hk f.c (a := b) (by omega) nq f.lay.cq f.qj
      (Subset.rfl : Q ⊆ Q) (by omega) (show 2*k + b ≤ (J \ X).card by omega)
      (fun _ => .inl (by omega))
  change (J \ X).card ≤ W.card + b at loss
  have large : J.card < U.card + W.card := by omega
  have ind := join_indep hk f.c.noR (f.pq.mono_left ap) (f.pj.mono_left ap)
    f.qj (uy.trans sdiff_subset) (wx.trans sdiff_subset) iu paths large (by omega) dense
  have bound := f.c.maxR _ ind
  have sub : Y ⊆ J \ X := fun _ h => mem_sdiff.mpr ⟨yj h,disjoint_left.mp sep h⟩
  have gap := overlap sub wx
  have ds := (diff_disjoint J Y).mono uy (show Y ∩ W ⊆ Y from inter_subset_left)
  have low := card_le_card (union_subset_union (Subset.rfl : U ⊆ U)
    (show Y ∩ W ⊆ W from inter_subset_right))
  rw [card_union_of_disjoint ds] at low
  omega


end UniformBridge.Reduction
