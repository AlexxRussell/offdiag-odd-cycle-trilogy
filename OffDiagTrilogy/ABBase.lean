module

public import OffDiagTrilogy.UniformBridgeMain
public import OffDiagTrilogy.CoprimeStability
public import OffDiagTrilogy.OffDiagDefs

@[expose] public section

/-! Stability on an independent set. The two variable cycle parameters
belong to red and blue. Green always has the longer forbidden cycle. -/

open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {P Q I J A Y : Finset V} {k m t l : ℕ}

lemma coprime_four (k : ℕ) : Nat.Coprime (2*k+1) (2*2) := by
  have h : Nat.Coprime (2*k+1) 2 := Nat.coprime_two_right.mpr ⟨k, rfl⟩
  exact h.mul_right h

lemma stability_on (hk : 3 ≤ k) (size : 3*k+1 ≤ I.card)
    (len : l = 2 ∨ l = k) (noB : ¬ cycleGraph (2*l+1) ⊑ B) (noG : ¬ cycleGraph (2*k+1) ⊑ G)
    (cov : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → B.Adj x y ∨ G.Adj x y)
    (dis : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)) :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = I ∧ Q.card ≤ P.card ∧ P.card ≤ 2*k ∧
      (Layout B G P Q ∨ l = k ∧ Layout G B P Q) := by
  let b := B.induce (I : Set V)
  let g := G.induce (I : Set V)
  have nb : ¬ cycleGraph (2*l+1) ⊑ b := fun h =>
    noB (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have ng : ¬ cycleGraph (2*k+1) ⊑ g := fun h =>
    noG (h.trans (SimpleGraph.Embedding.induce (I : Set V)).isContained)
  have col (x y : ↥I) (ne : x ≠ y) : b.Adj x y ∨ g.Adj x y :=
    cov x x.property y y.property (fun e => ne (Subtype.ext e))
  have order : 3*k+1 ≤ Fintype.card ↥I := by rwa [Fintype.card_coe]
  have split : ∃ C D : Finset ↥I, Disjoint C D ∧ C ∪ D = univ ∧
      D.card ≤ C.card ∧ C.card ≤ 2*k ∧
      (C11Stability.Side b g C D ∨ l = k ∧ C11Stability.Side g b C D) := by
    rcases len with rfl | rfl
    · obtain ⟨C,D,ds,u,le,hi,lay⟩ :=
        CoprimeStability.coprime_offdiag_unique_bipartite hk (by decide : 1 ≤ 2)
          (by omega) (coprime_four k) g b order (le_trans (by omega) order) (fun x y e => (col x y e).symm)
          (fun x y h => dis x y h.symm) ng nb
      exact ⟨C,D,ds,u,le,hi,.inl lay⟩
    · obtain ⟨C,D,ds,u,le,hi,lay⟩ :=
        C11Stability.universal_stability _ hk ↥I b g order col (fun x y => dis x y) nb ng
      exact ⟨C,D,ds,u,le,hi,lay.imp_right (fun h => ⟨rfl,h⟩)⟩
  obtain ⟨C,D,ds,all',le,lt,cases⟩ := split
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
  · rcases cases with ⟨i,j,k,l,x,hx,e⟩ | ⟨eq,i,j,k,l,x,hx,e⟩
    · exact .inl (lift_layout (I := I) ⟨i,j,k,l,x,by simpa only [mem_union] using hx,e⟩)
    · exact .inr ⟨eq,lift_layout (I := I) ⟨i,j,k,l,x,by simpa only [mem_union] using hx,e⟩⟩

/-- The maximizing color is red. Blue and green can swap when both lengths agree. -/
structure Palette (R B G : SimpleGraph V) (k m t l : ℕ) : Prop where
  redLength : t = 2 ∨ t = k
  blueLength : l = 2 ∨ l = k
  noR : ¬ cycleGraph (2*t+1) ⊑ R
  noB : ¬ cycleGraph (2*l+1) ⊑ B
  noG : ¬ cycleGraph (2*k+1) ⊑ G
  maxR : AlphaBound R m
  maxB : AlphaBound B m
  maxG : AlphaBound G m
  cover : ∀ x y, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y
  rb : ∀ x y, ¬ (R.Adj x y ∧ B.Adj x y)
  rg : ∀ x y, ¬ (R.Adj x y ∧ G.Adj x y)
  bg : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)

lemma Palette.swap (c : Palette R B G k m t k) : Palette R G B k m t k :=
  ⟨c.redLength,c.blueLength,c.noR,c.noG,c.noB,c.maxR,c.maxG,c.maxB,
   fun x y ne => (c.cover x y ne).imp_right Or.symm,c.rg,c.rb,fun x y e => c.bg x y e.symm⟩

lemma Palette.red (c : Palette R B G k m t l) {x y : V} (ne : x ≠ y)
    (nb : ¬ B.Adj x y) (ng : ¬ G.Adj x y) : R.Adj x y :=
  (c.cover x y ne).resolve_right (not_or.mpr ⟨nb,ng⟩)

/-- The two stable parts and the remaining vertices. -/
structure Board (R B G : SimpleGraph V) (k m t l : ℕ) (P Q J : Finset V) : Prop where
  c : Palette R B G k m t l
  pq : Disjoint P Q
  pj : Disjoint P J
  qj : Disjoint Q J
  size : P.card + Q.card = m
  total : m + J.card = 8*k+1
  red : IsIndep R (P ∪ Q)
  lay : Layout B G P Q

lemma Board.flip (f : Board R B G k m t l P Q J) : Board R B G k m t l Q P J :=
  ⟨f.c,f.pq.symm,f.qj,f.pj,by rw [add_comm,f.size],f.total,by rw [union_comm]; exact f.red,
    f.lay.flip⟩

lemma Board.cross (f : Board R B G k m t l P Q J) (p) (hp : p ∈ P) (q) (hq : q ∈ Q) :
    B.Adj p q ∨ G.Adj p q :=
  (f.c.cover p q (apart f.pq hp hq)).resolve_left
    (f.red p (mem_union_left _ hp) q (mem_union_right _ hq))

lemma Board.clean (f : Board R B G k m t l P Q J) :
    ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q := by
  obtain ⟨s,hs,h⟩ := f.lay.star
  exact ⟨s,hs,fun p hp q hq a b =>
    (f.cross p hp q hq).resolve_right fun e => (h p hp q hq e).elim a b⟩

lemma Board.redQ (f : Board R B G k m t l P Q J) : IsIndep R Q :=
  f.red.mono subset_union_right

lemma Palette.count (c : Palette R B G k m t l) {x : V} (hx : x ∉ A) :
    A.card ≤ (A.filter (R.Adj x)).card + (A.filter (B.Adj x)).card +
      (A.filter (G.Adj x)).card := by
  have sub : A ⊆ A.filter (R.Adj x) ∪ A.filter (B.Adj x) ∪ A.filter (G.Adj x) := by
    intro a ha
    have h := c.cover x a (fun e => hx (e.symm ▸ ha))
    simp only [mem_union,mem_filter,ha,true_and]
    exact (or_assoc).mpr h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

lemma Palette.count_two (c : Palette R B G k m t l) (ds : Disjoint Q Y)
    (ind : IsIndep B (Q ∪ Y)) (y) (hy : y ∈ Y) :
    Q.card ≤ (Q.filter (R.Adj y)).card + (Q.filter (G.Adj y)).card := by
  have h := c.count (disjoint_left.mp ds.symm hy)
  have e : Q.filter (B.Adj y) = ∅ := by
    ext x
    simp only [notMem_empty,iff_false,mem_filter]
    exact fun he => ind y (mem_union_right _ hy) x (mem_union_left _ he.1) he.2
  rw [e,card_empty,add_zero] at h
  exact h

/-- Choose the bipartite color on the red-independent set and record the complement. -/
theorem initial_frame [Fintype V] (hk : 3 ≤ k) (n : Fintype.card V = 8*k+1)
    (c : Palette R B G k m t l) (red : IsIndep R I) (size : I.card = m) (big : 3*k+1 ≤ m) :
    ∃ B' G' : SimpleGraph V, ∃ P Q J : Finset V,
      Board R B' G' k m t l P Q J ∧ Q.card ≤ P.card ∧ P.card ≤ 2*k := by
  have ge : 3*k+1 ≤ I.card := by omega
  obtain ⟨P,Q,pq,eq,le,hi,lay⟩ := stability_on hk ge c.blueLength c.noB c.noG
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
  rcases lay with lay | ⟨rfl, lay⟩
  · exact ⟨B,G,P,Q,J,⟨c,pq,pj,qj,np,tot,r,lay⟩,le,hi⟩
  · exact ⟨G,B,P,Q,J,⟨c.swap,pq,pj,qj,np,tot,r,lay⟩,le,hi⟩

lemma Board.move (f : Board R B G k m t l P Q J) {s : V} (hs : s ∈ Q)
    (full : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q)
    (none : ¬ ∃ p ∈ P, B.Adj p s) :
    Board R B G k m t l (insert s P) (Q.erase s) J := by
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

end OffDiagOdd.Bridge
