module

public import OffDiagTrilogy.UBBase

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace UniformBridge

variable {V : Type} {R B G : SimpleGraph V} {P Q I J Y : Finset V} {k m : ℕ}

lemma star_mem {s : V} (h : s ∈ P ∪ Q) : s ∈ P ∨ s ∈ Q := mem_union.mp h

lemma lift_layout {C D : Finset ↥I}
    (h : Layout (B.induce (I : Set V)) (G.induce (I : Set V)) C D) :
    Layout B G (C.map (Function.Embedding.subtype (· ∈ I)))
      (D.map (Function.Embedding.subtype (· ∈ I))) := by
  let f := Function.Embedding.subtype (· ∈ I)
  have ind (S : Finset ↥I) (i : IsIndep (B.induce (I : Set V)) S) : IsIndep B (S.map f) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact i a ha b hb
  have cl (S : Finset ↥I) (i : IsCliqueSet (G.induce (I : Set V)) S) :
      IsCliqueSet G (S.map f) := by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact i a ha b hb (fun e => ne (congrArg f e))
  obtain ⟨s,hs,e⟩ := h.star
  refine ⟨ind _ h.ip,ind _ h.iq,cl _ h.cp,cl _ h.cq,f s,?_,?_⟩
  · rcases star_mem hs with h | h
    · exact mem_union_left _ (mem_map.mpr ⟨s,h,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨s,h,rfl⟩)
  · intro x hx y hy adj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact (e a ha b hb adj).imp (congrArg f) (congrArg f)

lemma stability_on (hk : 4 ≤ k) (size : 3*k+1 ≤ I.card)
    (noB : ¬ cycleGraph (2*k+1) ⊑ B) (noG : ¬ cycleGraph (2*k+1) ⊑ G)
    (cov : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → B.Adj x y ∨ G.Adj x y)
    (dis : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)) :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = I ∧ Q.card ≤ P.card ∧ P.card ≤ 2*k ∧
      (Layout B G P Q ∨ Layout G B P Q) := by
  let b := B.induce (I : Set V)
  let g := G.induce (I : Set V)
  have nb : ¬ cycleGraph (2*k+1) ⊑ b := fun h =>
    noB (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have ng : ¬ cycleGraph (2*k+1) ⊑ g := fun h =>
    noG (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have col (x y : ↥I) (ne : x ≠ y) : b.Adj x y ∨ g.Adj x y :=
    cov x x.property y y.property (fun e => ne (Subtype.ext e))
  obtain ⟨C,D,ds,all',le,lt,cases⟩ :=
    C11Stability.universal_stability k (by omega) ↥I b g (by rwa [Fintype.card_coe])
      col (fun x y => dis x y) nb ng
  let f := Function.Embedding.subtype (· ∈ I)
  refine ⟨C.map f,D.map f,?_,?_,by simpa using le,by simpa using lt,?_⟩
  · refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,e⟩ := mem_map.mp hy
    exact disjoint_left.mp ds ha (f.injective e ▸ hb)
  · ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h <;> obtain ⟨a,_,rfl⟩ := mem_map.mp h <;> exact a.property
    · intro hx
      have hx' : (⟨x,hx⟩ : ↥I) ∈ C ∪ D := by rw [all']; exact mem_univ _
      rcases mem_union.mp hx' with h | h
      · exact mem_union_left _ (mem_map.mpr ⟨_,h,rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨_,h,rfl⟩)
  · rcases cases with ⟨i,j,k,l,x,hx,e⟩ | ⟨i,j,k,l,x,hx,e⟩
    · exact .inl (lift_layout (I := I) ⟨i,j,k,l,x,by simpa only [mem_union] using hx,e⟩)
    · exact .inr (lift_layout (I := I) ⟨i,j,k,l,x,by simpa only [mem_union] using hx,e⟩)

/-- Choose the bipartite color on the red-independent set and record the complement. -/
theorem initial_frame [Fintype V] (hk : 4 ≤ k) (n : Fintype.card V = 8*k+1)
    (c : Colors R B G k m) (red : IsIndep R I) (size : I.card = m) (big : 3*k+1 ≤ m) :
    ∃ B' G' : SimpleGraph V, ∃ P Q J : Finset V,
      Frame R B' G' k m P Q J ∧ Q.card ≤ P.card ∧ P.card ≤ 2*k := by
  have ge : 3*k+1 ≤ I.card := by omega
  obtain ⟨P,Q,pq,eq,le,hi,lay⟩ := stability_on hk ge c.noB c.noG
    (fun x hx y hy ne => (c.cover x y ne).resolve_left (red x hx y hy)) c.bg
  let J := Iᶜ
  have dj : Disjoint (P ∪ Q) J := by
    rw [eq]
    exact disjoint_left.mpr fun _ h k => (mem_compl.mp k) h
  obtain ⟨pj,qj⟩ := disjoint_union_left.mp dj
  have np : P.card + Q.card = m := by rw [← card_union_of_disjoint pq,eq,size]
  have tot : m + J.card = 8*k+1 := by
    have h := card_le_univ I
    unfold J
    rw [card_compl]
    omega
  have r : IsIndep R (P ∪ Q) := by rwa [eq]
  rcases lay with l | l
  · exact ⟨B,G,P,Q,J,⟨c,pq,pj,qj,np,tot,r,l⟩,le,hi⟩
  · exact ⟨G,B,P,Q,J,⟨c.swap,pq,pj,qj,np,tot,r,l⟩,le,hi⟩

lemma clique_insert {q : V} (cl : IsCliqueSet R Y) (h : ∀ y ∈ Y, R.Adj y q) :
    IsCliqueSet R (insert q Y) := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact (ne rfl).elim
  · exact (h y hy').symm
  · exact h x hx'
  · exact cl x hx' y hy' ne

lemma Frame.move (f : Frame R B G k m P Q J) {s : V} (hs : s ∈ Q)
    (full : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (none : ¬ ∃ p ∈ P, B.Adj p s) :
    Frame R B G k m (insert s P) (Q.erase s) J := by
  have sj := disjoint_left.mp f.qj hs
  have g : IsCliqueSet G (insert s P) :=
    clique_insert f.lay.cp fun p hp => (f.cross p hp s hs).resolve_left fun b => none ⟨p,hp,b⟩
  have i : IsIndep B (insert s P) := fun x hx y hy e =>
    f.c.bg x y ⟨e,g x hx y hy e.ne⟩
  have eq : insert s P ∪ Q.erase s = P ∪ Q := by
    ext x
    simp only [mem_union,mem_insert,mem_erase]
    grind
  have ds : Disjoint (insert s P) (Q.erase s) := by
    refine disjoint_left.mpr ?_
    intro x hx hq
    exact (mem_insert.mp hx).elim (mem_erase.mp hq).1
      (fun hp => disjoint_left.mp f.pq hp (mem_erase.mp hq).2)
  have dj : Disjoint (insert s P) J := by
    refine disjoint_left.mpr ?_
    intro x hx hj
    exact (mem_insert.mp hx).elim (fun e => sj (e ▸ hj)) (fun hp => disjoint_left.mp f.pj hp hj)
  have size : (insert s P).card + (Q.erase s).card = m := by
    rw [← card_union_of_disjoint ds,eq,card_union_of_disjoint f.pq,f.size]
  refine ⟨f.c,ds,dj,f.qj.mono_left (erase_subset _ _),size,f.total,by rw [eq]; exact f.red,
    i,f.lay.iq.mono (erase_subset _ _),g,f.lay.cq.mono (erase_subset _ _),
    s,mem_union_left _ (mem_insert_self _ _),?_⟩
  intro p hp q hq e
  rcases mem_insert.mp hp with h | h
  · exact .inl h
  have b := full p h q (mem_erase.mp hq).2 (apart f.pq h hs) (mem_erase.mp hq).1
  exact (f.c.bg p q ⟨b,e⟩).elim


end UniformBridge
