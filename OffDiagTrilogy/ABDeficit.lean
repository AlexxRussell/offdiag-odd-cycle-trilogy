module

public import OffDiagTrilogy.ABPaths
public import OffDiagTrilogy.ABRows

@[expose] public section

/-! Extend a pool using rows on the opposite side. For a five-cycle,
independence of the new rows is proved on the second anchor itself. -/

open C11Stability.CorePath UniformBridge.Reduction
open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {A U Q Y C J X : Finset V} {k m t l b d : ℕ}
variable {S : Finset V} {u v : V}

lemma close_edge_path (hk : 2 ≤ k) (e : R.Adj u v)
    (p : HasSimplePathIn R S (2 * k) u v) : cycleGraph (2 * k + 1) ⊑ R :=
  Segment.close p (by omega) e.symm

lemma close_ext1_path (hk : 2 ≤ k) {x : V} (p : HasSimplePathIn R S (2 * k - 1) u v)
    (hx : x ∉ S) (e : R.Adj v x) (e' : R.Adj x u) : cycleGraph (2 * k + 1) ⊑ R := by
  have step := Segment.prepend p hx e'
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at step
  exact close_edge_path hk e.symm step

lemma close_ext2_path (hk : 2 ≤ k) {x y : V} (p : HasSimplePathIn R S (2 * k - 2) u v)
    (hx : x ∉ S) (hy : y ∉ S) (hv : R.Adj v x) (e : R.Adj x y) (hu : R.Adj y u) :
    cycleGraph (2 * k + 1) ⊑ R := by
  have step := Segment.prepend p hy hu
  rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega] at step
  exact close_ext1_path hk step (by simp [hx, e.ne]) hv e

lemma extend_bound (ht : 2 ≤ t) (no : ¬ cycleGraph (2*t+1) ⊑ R) (bound : AlphaBound R m)
    (hu : IsIndep R U) (hq : IsIndep R Q) (size : U.card + d = m)
    (dq : Disjoint (A ∪ U) Q) (dy : Disjoint (A ∪ U) Y)
    (long : Links R A U t) (iy : IsIndep R Y)
    (deg : ∀ y ∈ Y, d+2 ≤ (Q.filter (R.Adj y)).card) : Y.card ≤ d := by
  have pair (y) (hy : y ∈ Y) : DeficitPair R Q U y y :=
    deficit_matching bound hu hq (disjoint_union_left.mp dq).2 size (deg y hy)
  have nq := disjoint_left.mp dq.symm
  have ny := disjoint_left.mp dy.symm
  have cross : ∀ u ∈ U, ∀ y ∈ Y, ¬ R.Adj u y := by
    intro u hu' y hy e
    have close {q v : V} (a : DeficitAttachment R Q U y q v) (vu : v ≠ u) : False :=
      no (close_ext2_path ht (long v a.memU u hu' vu) (ny hy) (nq a.memQ) e a.yq a.qu)
    obtain ⟨q, v, r, w, a, b, _, vw⟩ := pair y hy
    by_cases vu : v = u
    · exact close b (fun h => vw (vu.trans h.symm))
    exact close a vu

  have h := bound _ (indep_union hu iy cross)
  rw [card_union_of_disjoint (disjoint_union_left.mp dy).2] at h
  omega

lemma overlap (hx : X ⊆ J) (hy : Y ⊆ J) :
    X.card + Y.card ≤ J.card + (X ∩ Y).card := by
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter X Y
  omega

lemma common_pair {x y : V}
    (dx : C.card ≤ (C.filter (R.Adj x)).card + 1)
    (dy : C.card ≤ (C.filter (R.Adj y)).card + 1) (nc : 4 ≤ C.card) :
    2 ≤ (C.filter (R.Adj x) ∩ C.filter (R.Adj y)).card := by
  have := overlap (filter_subset (R.Adj x) C) (filter_subset (R.Adj y) C)
  omega

lemma dense_indep (no : ¬ cycleGraph 5 ⊑ R) (ds : Disjoint C Y)
    (nc : 4 ≤ C.card) (ny : 3 ≤ Y.card)
    (dense : ∀ x ∈ Y, C.card ≤ (C.filter (R.Adj x)).card + 1) : IsIndep R Y := by
  intro x hx y hy e
  obtain ⟨z,hz,zx,zy⟩ := pickTwo ny x y
  obtain ⟨u,hu,v,hv,uv⟩ := exists_two_distinct
    (common_pair (dense x hx) (dense z hz) nc) (common_pair (dense y hy) (dense z hz) nc)
  obtain ⟨ux,uz⟩ := mem_inter.mp hu
  obtain ⟨vy,vz⟩ := mem_inter.mp hv
  obtain ⟨uc,xu⟩ := mem_filter.mp ux
  obtain ⟨vc,yv⟩ := mem_filter.mp vy
  have out : v ∉ insert u ({x,z} : Finset V) := by
    simp [uv.symm,apart ds vc hx,apart ds vc hz]
  have out' : y ∉ insert u ({x,z} : Finset V) := by
    simp [apart ds.symm hy uc,e.ne.symm,zy.symm]
  have q := link_two (A := ({u} : Finset V)) (U := {x,z}) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) zx.symm (mem_singleton_self _) xu (mem_filter.mp uz).2
  rw [singleton_union] at q
  exact no (close_ext2_path (k := 2) (by decide) q out out'
    (mem_filter.mp vz).2 yv.symm e.symm)

/-- Delete one column per remaining pair of forest endpoints. All surviving
rows then have at most one green neighbor on a common set of columns. -/
lemma thin_rows (trim : Trim V k) (c : Palette R B G k m t l)
    (hb : b ≤ k-1) (nq : Q.card + b = 2*k) (qy : Disjoint Q Y)
    (cl : IsCliqueSet G Q) (blue : IsIndep B (Q ∪ Y)) :
    ∃ Z ⊆ Y, ∃ C ⊆ Q, Y.card ≤ Z.card + b ∧ 2*k ≤ C.card + 2*b ∧
      ∀ z ∈ Z, C.card ≤ (C.filter (R.Adj z)).card + 1 := by
  obtain ⟨L,I,t₀,T,ly,_,loss,ni,_,pairs,ends,_,green⟩ :=
    trim hb nq c.noG cl qy (Subset.rfl : Q ⊆ Q) (by omega)
  obtain ⟨C,sub,width,thin⟩ := HallPaths.thin_pairs (Q \ I) (T := T) (fun D h => (ends D h).2)
  have cq := sub.trans sdiff_subset
  refine ⟨Y \ L,sdiff_subset,C,cq,?_,?_,?_⟩
  · have := card_sdiff_add_card_eq_card ly
    omega
  · have := le_card_sdiff I Q
    omega
  intro z hz
  have cov : C ⊆ C.filter (R.Adj z) ∪ (C ∩ (Q \ I).filter (G.Adj z)) := by
    intro x hx
    have zy := (mem_sdiff.mp hz).1
    have nb := blue z (mem_union_right _ zy) x (mem_union_left _ (cq hx))
    rcases c.cover z x (apart qy.symm zy (cq hx)) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨sub hx,h.resolve_left nb⟩⟩)
  have := (card_le_card cov).trans (card_union_le _ _)
  have := HallPaths.thin_bound thin (green z hz)
  omega

end OffDiagOdd.Bridge
