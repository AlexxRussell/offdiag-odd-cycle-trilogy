module

public import OffDiagTrilogy.ABSevenJoin
public import OffDiagTrilogy.ABSevenInsert

@[expose] public section

open SimpleGraph Finset UniformBridge UniformBridge.HallPaths C11Stability.CorePath
open scoped Classical

namespace OffDiagOdd.Bridge.Seven

variable {V : Type} {R B G : SimpleGraph V} {A P Q J S C : Finset V} {m t l : ℕ}

/-- The center is either live or has been removed from the larger clique.
In the latter case it extends the opposite clique as well. -/
structure Position (R B G : SimpleGraph V) (m t l : ℕ) (P Q J A : Finset V) : Prop where
  f : Board R B G 3 m t l P Q J
  big : 10 ≤ m
  sub : A ⊆ P
  order : Q.card ≤ A.card
  live : ∃ s, Live B A Q s
  good : ∀ x ∈ J, Good B G A x ∨ Good B G Q x
  extra : A ≠ P → ∃ s ∈ P, A = P.erase s ∧ IsCliqueSet G (insert s Q) ∧
    ∀ x ∈ A, ∀ y ∈ Q, B.Adj x y

lemma Position.sizes (p : Position R B G m t l P Q J A) :
    4 ≤ Q.card ∧ P.card ≤ 6 ∧ P.card ≤ A.card+1 ∧ (A = P ∨ Q.card ≤ 5) := by
  have := C11Stability.clique_bound (by decide : 3 ≤ 3) p.f.c.noG p.f.lay.cp
  have := p.f.size
  have := p.big
  by_cases e : A = P
  · subst A
    exact ⟨by omega,by omega,by omega,.inl rfl⟩
  obtain ⟨s,hs,rfl,cl,_⟩ := p.extra e
  have h := C11Stability.clique_bound (by decide : 3 ≤ 3) p.f.c.noG cl
  rw [card_insert_of_notMem (disjoint_left.mp p.f.pq hs)] at h
  rw [card_erase_of_mem hs]
  omega

lemma Position.blue (p : Position R B G m t l P Q J A) :
    IsIndep B (Q ∪ heavy B A J) ∧ (heavy B A J).card ≤ P.card ∧
      (heavy B Q J).card ≤ 6 := by
  have f := p.f
  obtain ⟨s,h⟩ := p.live
  obtain ⟨hl,lk⟩ := f.c.rangeB le_rfl
  obtain ⟨nq,np,_,_⟩ := p.sizes
  have := p.order
  have aq := f.pq.mono_left p.sub
  have aj := f.pj.mono_left p.sub
  have i := extend_heavy hl f.c.noB aq aj f.qj (by omega) (by omega)
    f.lay.iq s h.core h.left h.right
  have j := extend_heavy hl f.c.noB aq.symm f.qj aj (by omega) (by omega)
    (f.lay.ip.mono p.sub) s h.flip.core h.flip.left h.flip.right
  have ni := f.c.maxB _ i
  have nj := f.c.maxB _ j
  rw [card_union_of_disjoint (f.qj.mono_right (heavy_sub _ _ _))] at ni
  rw [card_union_of_disjoint (aj.mono_right (heavy_sub _ _ _))] at nj
  have := f.size
  exact ⟨i,by omega,by omega⟩

lemma trim_five (cl : IsCliqueSet G P) (no : ¬ cycleGraph 7 ⊑ G)
    (pj : Disjoint P J) (ap : A ⊆ P) (na : 5 ≤ A.card) (np : P.card ≤ 6) :
    ∃ C ⊆ A, ∃ L ⊆ J, 4 ≤ C.card ∧ P.card + L.card ≤ 6 ∧ 4 + L.card ≤ C.card ∧ P.card ≤ C.card + 1 ∧
      (6 ≤ A.card → 6 ≤ C.card) ∧ ∀ x ∈ J \ L, (C.filter (G.Adj x)).card ≤ 1 := by
  have := card_le_card ap
  by_cases h : P.card = 6
  · refine ⟨A,Subset.rfl,∅,empty_subset _,by omega,by simp [h],by simp; omega,by omega,id,?_⟩
    intro x hx
    exact (card_le_card (filter_subset_filter (G.Adj x) ap)).trans
      (full h no cl pj x (mem_sdiff.mp hx).1)
  obtain ⟨C,ca,L,lj,nc,nl,sum,deg⟩ := five (by omega : A.card = 5) no (cl.mono ap)
    (pj.mono_left ap)
  exact ⟨C,ca,L,lj,nc,by omega,by omega,by omega,by omega,deg⟩

lemma make_band (c : Palette R B G 3 m t l) (aj : Disjoint A J) (sj : S ⊆ J)
    (ca : C ⊆ A) (nc : 4 ≤ C.card) (ns : 13 ≤ S.card) (small : (heavy B A J).card ≤ 6)
    (green : ∀ x ∈ S, (C.filter (G.Adj x)).card ≤ 1) :
    ∃ H L d, Band R S C H L d ∧ ∀ x ∈ S, Good B G A x → x ∈ H := by
  let L := S \ heavy B A J
  have ls : L ⊆ S := sdiff_subset
  have many : S.card ≤ L.card + 6 := by
    have := le_card_sdiff (heavy B A J) S
    unfold L
    omega
  have ds := aj.mono ca sj
  have count (x) (hx : x ∈ S) :
      (miss R C x).card ≤ (A.filter (B.Adj x)).card + (C.filter (G.Adj x)).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro z hz
    obtain ⟨zc,nr⟩ := mem_filter.mp hz
    rcases (c.cover x z (apart ds.symm hx zc)).resolve_left nr with b|g
    · exact mem_union_left _ (mem_filter.mpr ⟨ca zc,b⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨zc,g⟩)
  have lightL (x) (hx : x ∈ L) : (miss R C x).card ≤ 2 := by
    have := light (mem_sdiff.mpr ⟨sj (ls hx),(mem_sdiff.mp hx).2⟩ : x ∈ J \ heavy B A J)
    have := green x (ls hx)
    have := count x (ls hx)
    omega
  by_cases six : 6 ≤ C.card
  · refine ⟨L,L,2,⟨ds,ls,ls,many,six,by decide,lightL,
      fun x hx => Nat.le_succ_of_le (lightL x hx),by omega⟩,?_⟩
    intro x hx good
    exact mem_sdiff.mpr ⟨hx,fun h => (show ¬ 2 ≤ (A.filter (B.Adj x)).card by
      have := good.light; omega) (mem_filter.mp h).2⟩
  refine ⟨goodSet B G A S,L,1,⟨ds,filter_subset _ _,ls,many,nc,by decide,?_,lightL,
    fun h => (six h).elim⟩,fun _ hx g => mem_filter.mpr ⟨hx,g⟩⟩
  intro x hx
  obtain ⟨xs,g⟩ := mem_filter.mp hx
  have := count x xs
  have := green x xs
  have := card_le_card (filter_subset_filter (G.Adj x) ca)
  rcases g with h | ⟨h,k⟩ <;> omega

/-- Two cliques of order at least five leave at least thirteen exterior
rows after both trimmings. -/
lemma balanced (p : Position R B G m t l P Q J A) (q : 5 ≤ Q.card) : False := by
  have f := p.f
  obtain ⟨_,np,_,extra⟩ := p.sizes
  obtain ⟨_,ny,nx⟩ := p.blue
  have na := q.trans p.order
  have le := p.order.trans (card_le_card p.sub)
  obtain ⟨C,ca,L,_,nc,nl,lc,pc,ac,greenC⟩ := trim_five f.lay.cp f.c.noG f.pj p.sub na np
  obtain ⟨D,dq,M,_,nd,nm,md,qd₁,qd,greenD⟩ := trim_five f.lay.cq f.c.noG f.qj
    (Subset.rfl : Q ⊆ Q) q (by omega)
  let S := J \ (L ∪ M)
  have sj : S ⊆ J := sdiff_subset
  have sl : S ⊆ J \ L := sdiff_subset_sdiff (Subset.refl _) subset_union_left
  have sm : S ⊆ J \ M := sdiff_subset_sdiff (Subset.refl _) subset_union_right
  have := f.size
  have := f.total
  have lost : J.card ≤ S.card + L.card + M.card := by
    have := le_card_sdiff (L ∪ M) J
    have := card_union_le L M
    unfold S
    omega
  have ns : 13 ≤ S.card := by omega
  have gap : m+2 ≤ S.card ∨ 6 ≤ C.card ∧ 6 ≤ D.card := by
    rcases extra with eq | h
    · rw [eq] at ac
      omega
    omega
  have room : m+3 ≤ S.card ∨ 5 ≤ C.card ∧ 5 ≤ D.card := by omega
  obtain ⟨H,U,d,a,goodC⟩ := make_band f.c (f.pj.mono_left p.sub) sj ca nc ns (ny.trans np)
    (fun x hx => greenC x (sl hx))
  obtain ⟨F,W,e,b,goodD⟩ := make_band f.c f.qj sj dq nd ns nx (fun x hx => greenD x (sm hx))
  have cover : S ⊆ H ∪ F := fun x hx =>
    mem_union.mpr ((p.good x (sj hx)).imp (goodC x hx) (goodD x hx))
  have cd := f.pq.mono (ca.trans p.sub) dq
  rcases le_total F.card H.card with h|h
  · exact ordered a b f.c.noR f.c.redLength f.c.maxR cd cover h ns (by omega)
      (by omega) (by omega)
  · exact ordered b a f.c.noR f.c.redLength f.c.maxR cd.symm (by rwa [union_comm])
      h ns (by omega) (by omega) (by omega)

end OffDiagOdd.Bridge.Seven
