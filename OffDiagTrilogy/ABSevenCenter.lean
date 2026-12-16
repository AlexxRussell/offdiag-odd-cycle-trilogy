module

public import OffDiagTrilogy.ABSevenSingle

@[expose] public section

open SimpleGraph Finset UniformBridge UniformBridge.HallPaths C11Stability.CorePath
open scoped Classical

namespace OffDiagOdd.Bridge.Seven

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U H : Finset V} {m t l : ℕ}

lemma opposite_empty (c : Palette R B G 3 m t l)
    (ds : Disjoint A Q) (aj : Disjoint A J) (qj : Disjoint Q J)
    (na : 3 ≤ A.card) (nq : 3 ≤ Q.card)
    (fullB : ∀ x ∈ A, ∀ y ∈ Q, B.Adj x y) {x : V} (hx : x ∈ J)
    (touch : (A.filter (B.Adj x)).card ≠ 0) : (Q.filter (B.Adj x)).card = 0 := by
  by_contra h
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero touch)
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨aa,xa⟩ := mem_filter.mp ha
  obtain ⟨qq,xq⟩ := mem_filter.mp hq
  have := c.rangeB le_rfl
  have path := alternate (m := l) (by omega) ds (by omega) (by omega) fullB aa qq
  have out : x ∉ A ∪ Q := disjoint_right.mp (disjoint_union_left.mpr ⟨aj,qj⟩) hx
  exact c.noB ((path.prepend out xa).close (by omega) xq.symm)

/-- A green path through the common center prohibits any exterior vertex
from touching both residual cliques in green. -/
lemma green_empty (f : Board R B G 3 m t l P Q J) (np : P.card = 6) (nq : Q.card = 4)
    {s : V} (hs : s ∈ P) (cl : IsCliqueSet G (insert s Q))
    {x : V} (hx : x ∈ J) (touch : ((P.erase s).filter (G.Adj x)).card ≠ 0) :
    (Q.filter (G.Adj x)).card = 0 := by
  by_contra h
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero touch)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨aa,xa⟩ := mem_filter.mp ha
  obtain ⟨vv,xv⟩ := mem_filter.mp hv
  obtain ⟨q,hq,qv⟩ := pickOne (T := Q) (by omega) v
  have sq := cl s (mem_insert_self _ _) q (mem_insert_of_mem hq) (apart f.pq hs hq)
  have left := clique_segment (n := 3) (by decide) (by omega) f.lay.cp
    (mem_of_mem_erase aa) hs (mem_erase.mp aa).1
  have right := clique_segment (n := 3) (by decide) (by omega) f.lay.cq hq vv qv
  have out := disjoint_right.mp (disjoint_union_left.mpr ⟨f.pj,f.qj⟩) hx
  exact f.c.noG (((left.append right f.pq sq).prepend out xa).close (by decide) xv.symm)

lemma reverse_pool (c : Palette R B G 3 m t l) (ds : Disjoint Q U) (nq : Q.card = 4)
    (sub : H ⊆ U) (n : 4 ≤ H.card)
    (rows : ∀ x ∈ U, (miss R Q x).card ≤ 2) (allRed : ∀ x ∈ H, (miss R Q x).card = 0) :
    IsIndep R U := by
  intro x hx y hy e
  refine no_edge (U := Q ∪ U) c.noR c.redLength ?_ e
  refine wide_paths ds sub n hx hy e.ne ?_ ?_ ?_
  · intro u hu
    have := slot_bound R Q x u
    have := rows x hx
    have := allRed u hu
    omega
  · intro v hv
    have := slot_bound R Q v y
    have := rows y hy
    have := allRed v hv
    omega
  · intro u hu v hv
    have := slot_bound R Q u v
    have := allRed u hu
    have := allRed v hv
    omega

/-- If too few rows are good on the five residual columns, work on the
four opposite columns. A row with one blue neighbor and a green neighbor
on the first side is completely red on the second. -/
lemma center (p : Position R B G m t l P Q J A) (np : P.card = 6) (nq : Q.card = 4)
    (ne : A ≠ P) (few : (goodSet B G A J).card ≤ 3) : False := by
  have f := p.f
  obtain ⟨s,hs,rfl,cl,fullB⟩ := p.extra ne
  have na : (P.erase s).card = 5 := by rw [card_erase_of_mem hs,np]
  have ns : (insert s Q).card = 5 := by
    rw [card_insert_of_notMem (disjoint_left.mp f.pq hs),nq]
  have ds := disjoint_insert_left.mpr ⟨disjoint_left.mp f.pj hs,f.qj⟩
  obtain ⟨D,dq,L,_,nd,nl,_,green⟩ := five ns f.c.noG cl ds
  let U := (J \ L) \ goodSet B G (P.erase s) J
  let H := U \ heavy B (P.erase s) J
  have uj : U ⊆ J := sdiff_subset.trans sdiff_subset
  have hu : H ⊆ U := sdiff_subset
  have := f.size
  have := f.total
  have nu : 11 ≤ U.card := by
    have := le_card_sdiff L J
    have := le_card_sdiff (goodSet B G (P.erase s) J) (J \ L)
    unfold U
    omega
  have nh : 4 ≤ H.card := by
    have := p.blue.2.1
    have := le_card_sdiff (heavy B (P.erase s) J) U
    unfold H
    omega
  have bad (x) (hx : x ∈ U) : ¬ Good B G (P.erase s) x :=
    fun g => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨uj hx,g⟩)
  have nb (x) (hx : x ∈ U) : (Q.filter (B.Adj x)).card = 0 :=
    opposite_empty f.c (f.pq.mono_left (erase_subset _ _)) (f.pj.mono_left (erase_subset _ _))
      f.qj (by omega) (by omega) fullB (uj hx) (fun h => bad x hx (.inl h))
  have missG (x) (hx : x ∈ U) : (miss R Q x).card ≤ (Q.filter (G.Adj x)).card := by
    have := f.c.count (disjoint_right.mp f.qj (uj hx))
    have := miss_degree R Q x
    have := nb x hx
    omega
  have ind : IsIndep R U := by
    refine reverse_pool f.c (f.qj.mono_right uj) nq hu nh ?_ ?_
    · intro x hx
      have small := green x (mem_sdiff.mp hx).1
      have sub : Q.filter (G.Adj x) ⊆ D.filter (G.Adj x) ∪ (insert s Q \ D) := by
        intro z hz
        obtain ⟨zq,xz⟩ := mem_filter.mp hz
        by_cases zd : z ∈ D
        · exact mem_union_left _ (mem_filter.mpr ⟨zd,xz⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_insert_of_mem zq,zd⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      have := card_sdiff_add_card_eq_card dq
      have := missG x hx
      omega
    intro x hx
    have blu := light (mem_sdiff.mpr ⟨uj (hu hx),(mem_sdiff.mp hx).2⟩ :
      x ∈ J \ heavy B (P.erase s) J)
    have g := green_empty f np nq hs cl (uj (hu hx)) (fun h => bad x (hu hx) (.inr ⟨blu,h⟩))
    have := missG x (hu hx)
    omega
  have := f.c.maxR _ ind
  omega

end OffDiagOdd.Bridge.Seven
