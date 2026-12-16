module

public import OffDiagTrilogy.ABSingle
public import OffDiagTrilogy.ABPrepare

@[expose] public section

/-! The two-anchor case and the general elimination theorem. -/

open UniformBridge.Reduction
open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U W X Y : Finset V}
  {k m t l a b : ℕ}

/-- Two dense rows share a column. It lies outside the entire support
of the other anchor, as does any row exclusive to the first pool. -/
lemma join_pools (hk : 2 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ R)
    (aq : Disjoint A Q) (aj : Disjoint A J) (qj : Disjoint Q J)
    (uj : U ⊆ J) (wj : W ⊆ J) (i : IsIndep R U) (p : Pool R Q W k)
    (large : J.card < U.card + W.card) (na : 5 ≤ A.card)
    (dense : ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) :
    IsIndep R (U ∪ W) := by
  have := overlap uj wj
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (U ∩ W).card by omega)
  obtain ⟨wu, ww⟩ := mem_inter.mp hw
  have iw := p.ind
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
  exact no (close_ext2_path hk (p.link w ww y hy wy) outx outz e.symm xz wz.symm)

/-- For a full first clique and loss at most one on the other side, the
two pools intersect and cover all but at most b vertices of J. -/
lemma dual (trim : Trim V k) (hall : Hall V k) (hk : 4 ≤ k)
    (f : Board R B G k m t l P Q J) (np : P.card = 2*k) (nq : Q.card + b = 2*k)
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
    build_pool trim hall hk f.c (a := b) (by omega) nq f.lay.cq f.qj
      (Subset.rfl : Q ⊆ Q) (by omega) (show 2*k + b ≤ (J \ X).card by omega)
      (fun _ => .inl (by omega))
  change (J \ X).card ≤ W.card + b at loss
  have large : J.card < U.card + W.card := by omega
  have ind := join_pools (f.c.rangeR (by omega)).1 f.c.noR (f.pq.mono_left ap) (f.pj.mono_left ap)
    f.qj (uy.trans sdiff_subset) (wx.trans sdiff_subset) iu paths large (by omega) dense
  have bound := f.c.maxR _ ind
  have sub : Y ⊆ J \ X := fun _ h => mem_sdiff.mpr ⟨yj h,disjoint_left.mp sep h⟩
  have gap := overlap sub wx
  have ds := (diff_disjoint J Y).mono uy (show Y ∩ W ⊆ Y from inter_subset_left)
  have low := card_le_card (union_subset_union (Subset.rfl : U ⊆ U)
    (show Y ∩ W ⊆ W from inter_subset_right))
  rw [card_union_of_disjoint ds] at low
  omega

/-- Start with the blue-heavy set defined on the full initial anchor.
The first trimming works in all cases, and loses no labels when a = 0. -/
lemma eliminate_large (trim : Trim V k) (hall : Hall V k) (hk : 4 ≤ k) (f : Board R B G k m t l P Q J)
    (np : P.card + a = 2*k) (nq : Q.card + b = 2*k) (ab : a ≤ b) (sum : a+b ≤ k-1)
    (ap : A ⊆ P) (na : P.card ≤ A.card + 1)
    (blue : IsIndep B (Q ∪ heavy B A J)) (ny : (heavy B A J).card ≤ P.card)
    (second : a = 0 → b ≤ 1 → Disjoint (heavy B A J) (heavy B Q J) ∧
      IsIndep B (A ∪ heavy B Q J) ∧ (heavy B Q J).card ≤ 2*k)
    (width : 0 < a → 2*a + (P.card - A.card) + 2 ≤ k ∨
      (2*a + (P.card - A.card) + 1 ≤ k ∧ 5*k ≤ 2*(goodSet B G A J).card)) : False := by
  have yj : heavy B A J ⊆ J := filter_subset _ _
  have nw : 2*k + a ≤ (J \ heavy B A J).card := by
    have := f.size
    have := f.total
    have := card_sdiff_add_card_eq_card yj
    omega
  obtain ⟨U,uw,loss,paths,dense⟩ := build_pool trim hall hk f.c (by omega) np f.lay.cp f.pj
    ap na nw width
  by_cases other : 0 < a ∨ 2 ≤ b
  · exact OffDiagOdd.Bridge.single_anchor trim (critical_large hk) hk f np nq ab other
      ap yj blue ny uw loss paths
  have zero : a = 0 := by omega
  have small : b ≤ 1 := by omega
  obtain ⟨sep,_,nx⟩ := second zero small
  exact dual trim hall hk f (by omega) nq small ap na yj ny sep nx uw
    (by omega) paths.ind (dense zero)

abbrev Eliminates (V : Type) (k : ℕ) : Prop :=
  ∀ {R B G : SimpleGraph V} {I : Finset V} {t l : ℕ},
    Palette R B G k I.card t l → IsIndep R I → 3*k+1 ≤ I.card → False

theorem large [Fintype V] (hk : 4 ≤ k) (n : Fintype.card V = 8*k+1) : Eliminates V k := by
  intro R B G I t l colors red big
  obtain ⟨B',G',P,Q,J,A,a,d,f,np,nq,le,sum,ap,na,blue,ny,second,width⟩ :=
    OffDiagOdd.Bridge.prepare_frame (by omega) n colors red rfl big
  refine eliminate_large ?_ ?_ hk f np nq le sum ap na blue ny second width
  · intro G P W A a ha np noG cl ds ap na
    exact maximal_forest_trim hk ha np noG cl ds ap na
  · intro R B G A U H T j u v hj jk ds hu hv ne sub nu nv nh cov pairs sep four row width
    exact hall_paths hk hj jk ds hu hv ne sub nu nv nh cov pairs sep four row width

end OffDiagOdd.Bridge
