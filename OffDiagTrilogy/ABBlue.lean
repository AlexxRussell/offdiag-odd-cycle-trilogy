module

public import OffDiagTrilogy.ABBase

@[expose] public section

/-! The blue extension argument with an arbitrary forbidden half-length
of at least two. A live star center can be used as a path endpoint. -/

open C11Stability.CorePath C11Stability.Exterior
open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J Y : Finset V} {k m t l : ℕ}

private lemma full_core {s : V} (l : Live B A Q s) :
    ∀ a ∈ A.erase s, ∀ q ∈ Q.erase s, B.Adj a q :=
  fun a ha q hq => l.core a (mem_erase.mp ha).2 q (mem_erase.mp hq).2
    (mem_erase.mp ha).1 (mem_erase.mp hq).1

private lemma core_size (h : k + 1 ≤ A.card) (s : V) : k ≤ (A.erase s).card :=
  le_trans (by omega : k ≤ A.card - 1) pred_card_le_card_erase

private lemma heavy_attachment {x : V} (hx : x ∈ heavy B A J) (s : V) :
    ∃ a ∈ A.erase s, B.Adj x a := by
  obtain ⟨a,ha,ne⟩ := pickOne (mem_filter.mp hx).2 s
  exact ⟨a,mem_erase.mpr ⟨ne,(mem_filter.mp ha).1⟩,(mem_filter.mp ha).2⟩

/-- An attachment away from the center and any edge to the opposite core
would close a path of length `2*k-1`. -/
private lemma avoids_core {s : V} (l : Live B A Q s)
    (hk : 2 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ B)
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card)
    {x q : V} (hx : x ∈ heavy B A J) (hq : q ∈ Q.erase s) : ¬ B.Adj x q := by
  intro e
  obtain ⟨a,ha,xa⟩ := heavy_attachment hx s
  have path := alternate (by omega) (ds.mono (erase_subset s A) (erase_subset s Q))
    (core_size na s) (core_size nq s) (full_core l) ha hq
  have hj := heavy_sub B A J hx
  have out : x ∉ A.erase s ∪ Q.erase s := by
    simp [disjoint_left.mp da.symm hj,disjoint_left.mp dq.symm hj]
  exact no ((path.prepend out xa).close (by omega) e.symm)

lemma separate_heavy {s : V} (l : Live B A Q s) (hk : 2 ≤ k)
    (no : ¬ cycleGraph (2*k+1) ⊑ B)
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card) :
    Disjoint (heavy B Q J) (heavy B A J) := by
  refine disjoint_left.mpr ?_
  intro x hq ha
  obtain ⟨q,hq',xq⟩ := heavy_attachment hq s
  exact avoids_core l hk no ds da dq na nq ha hq' xq

/-- When the first endpoint is the center, start with its surviving edge
and complete the path in the full crossing. -/
private lemma anchor_path {s : V} (l : Live B A Q s) (hk : 2 ≤ k)
    (ds : Disjoint A Q) (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A.erase s) (ab : a ≠ b) :
    Segment B (A ∪ Q.erase s) (2*(k-1)+1) a b := by
  have d := ds.mono (erase_subset s A) (erase_subset s Q)
  have np := core_size na s
  have nd := core_size nq s
  have sub := union_subset_union (erase_subset s A) (Subset.rfl : Q.erase s ⊆ Q.erase s)
  by_cases h : a = s
  · subst a
    obtain ⟨q,hq,sq⟩ := l.left ha
    have qd : q ∈ Q.erase s := mem_erase.mpr ⟨(apart ds ha hq).symm,hq⟩
    have path := alternate (m := k-1) (by omega) d.symm (by omega) (by omega)
      (full_core l.flip) qd hb
    have out : s ∉ Q.erase s ∪ A.erase s := by simp
    apply (path.prepend out sq).mono
    rw [union_comm (Q.erase s)]
    exact insert_subset (mem_union_left _ ha) sub
  · exact (alternate_same (m := k-1) (by omega) d (by omega) (by omega)
      (full_core l) (mem_erase.mpr ⟨h,ha⟩) hb ab).mono sub

/-- Restore the center in `Q` using its neighbor in the initial anchor.
Its neighbor may be lost when columns are subsequently removed. -/
lemma extend_heavy (hk : 2 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ R)
    (ds : Disjoint A Q) (da : Disjoint A Y) (dq : Disjoint Q Y)
    (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card) (iq : IsIndep R Q)
    (s : V) (star : ∀ a ∈ A, ∀ q ∈ Q, a ≠ s → q ≠ s → R.Adj a q)
    (ea : s ∈ A → ∃ q ∈ Q, R.Adj s q) (eq : s ∈ Q → ∃ a ∈ A, R.Adj a s) :
    IsIndep R (Q ∪ heavy R A Y) := by
  have l : Live R A Q s := ⟨star,ea,eq⟩
  have out {x : V} (hx : x ∈ heavy R A Y) : x ∉ A ∪ Q.erase s := by
    have hy := heavy_sub R A Y hx
    simp [disjoint_left.mp da.symm hy,disjoint_left.mp dq.symm hy]
  have avoid {x y b : V} (hx : x ∈ heavy R A Y) (hy : y ∉ A ∪ Q.erase s)
      (hb : b ∈ A.erase s) (yb : R.Adj y b) : ¬ R.Adj x y := by
    intro e
    obtain ⟨a,ha,xa⟩ := heavy_attachment hx b
    obtain ⟨ab,ha'⟩ := mem_erase.mp ha
    have path := anchor_path l hk ds na nq ha' hb ab
    have hy' : y ∉ insert x (A ∪ Q.erase s) := by simp [e.ne.symm,hy]
    apply no
    rw [show 2*k+1 = 2*(k-1)+1+1+1 by omega]
    exact ((path.prepend (out hx) xa).prepend hy' e.symm).close (by omega) yb.symm
  refine indep_union iq ?_ ?_
  · intro x hx y hy
    obtain ⟨b,hb,yb⟩ := heavy_attachment hy s
    exact avoid hx (out hy) hb yb
  · intro q hq x hx e
    by_cases h : q = s
    · subst q
      obtain ⟨b,hb,bs⟩ := eq hq
      have os : s ∉ A ∪ Q.erase s := by simp [disjoint_left.mp ds.symm hq]
      exact avoid hx os (mem_erase.mpr ⟨apart ds hb hq,hb⟩) bs.symm e.symm
    · exact avoids_core l hk no ds da dq na nq hx (mem_erase.mpr ⟨h,hq⟩) e.symm

lemma Palette.rangeB (c : Palette R B G k m t l) (hk : 3 ≤ k) : 2 ≤ l ∧ l ≤ k := by
  have := c.blueLength
  omega

private lemma not_both (hk : 2 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ B)
    (ds : Disjoint P Q) (np : k ≤ P.card) (nq : k ≤ Q.card)
    (ip : IsIndep B P) (iq : IsIndep B Q)
    (full : ∀ p ∈ P, ∀ q ∈ Q, B.Adj p q) {x : V}
    (tp : Touch B P x) (tq : Touch B Q x) : False := by
  have out : x ∉ P ∪ Q := by simp [tp.outside ip,tq.outside iq]
  obtain ⟨a,ha,xa⟩ := tp
  obtain ⟨b,hb,xb⟩ := tq
  have path := alternate (by omega) ds np nq full ha hb
  exact no ((path.prepend out xa).close (by omega) xb.symm)

private lemma zero_or_touch (B : SimpleGraph V) (P : Finset V) (x : V) :
    (P.filter (B.Adj x)).card = 0 ∨ Touch B P x := by
  by_cases h : (P.filter (B.Adj x)).card = 0
  · exact .inl h
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact .inr ⟨p,mem_filter.mp hp⟩

private lemma degree_le_one {x s : V} (h : ∀ p ∈ P, B.Adj x p → p = s) :
    (P.filter (B.Adj x)).card ≤ 1 := by
  have sub : P.filter (B.Adj x) ⊆ {s} := by
    intro p hp
    obtain ⟨hp',xp⟩ := mem_filter.mp hp
    exact mem_singleton.mpr (h p hp' xp)
  exact (card_le_card sub).trans (by simp)

/-- If the center has only one possible blue attachment in Q, choose its
green cross-edge away from the exterior vertex's green neighbor in Q.
The cross-edge joins two disjoint clique paths of order k. -/
lemma green_cross_obstruction (hk : 3 ≤ k) (f : Board R B G k m t l P Q J)
    (np : k ≤ P.card) (nq : k ≤ Q.card) {x s b : V}
    (hx : x ∈ J) (hs : s ∈ P) (xs : B.Adj x s)
    (unique : ∀ q ∈ Q, B.Adj s q → q = b) :
    (P.filter (G.Adj x)).card = 0 ∨ (Q.filter (G.Adj x)).card = 0 := by
  rcases zero_or_touch G P x with h | ⟨u,hu,xu⟩
  · exact .inl h
  rcases zero_or_touch G Q x with h | ⟨v,hv,xv⟩
  · exact .inr h
  obtain ⟨q,hq,qb,qv⟩ := pickTwo (T := Q) (by omega) b v
  have sq := (f.cross s hs q hq).resolve_left fun e => qb (unique q hq e)
  have us : u ≠ s := fun e => f.c.bg x s ⟨xs,e ▸ xu⟩
  have p := clique_segment (by omega) np f.lay.cp hu hs us
  have r := clique_segment (by omega) nq f.lay.cq hq hv qv
  have out : x ∉ P ∪ Q := by
    simp [disjoint_left.mp f.pj.symm hx,disjoint_left.mp f.qj.symm hx]
  exfalso
  apply f.c.noG
  rw [two_mul]
  exact ((p.append r f.pq sq).prepend out xu).close (by omega) xv.symm

/-- Orient the star so its center lies outside Q. Touching both parts
forces the only blue attachment in P to be the center, and the attachments
of the center and the exterior vertex in Q to coincide. -/
private lemma good_of_touching_both (hk : 3 ≤ k) (f : Board R B G k m t l P Q J)
    (np : k+1 ≤ P.card) (nq : k+1 ≤ Q.card) {s x : V}
    (live : Live B P Q s) (sq : s ∉ Q) (hx : x ∈ J)
    (tp : Touch B P x) (tq : Touch B Q x) : Good B G P x ∨ Good B G Q x := by
  obtain ⟨hl,lk⟩ := f.c.rangeB hk
  have ds := f.pq.mono_left (erase_subset s P)
  have ne : k ≤ (P.erase s).card :=
    le_trans (by omega : k ≤ P.card - 1) pred_card_le_card_erase
  have full (p) (hp : p ∈ P.erase s) (q) (hq : q ∈ Q) : B.Adj p q :=
    live.core p (mem_of_mem_erase hp) q hq (mem_erase.mp hp).1 (fun e => sq (e ▸ hq))
  have only (p) (hp : p ∈ P) (xp : B.Adj x p) : p = s := by
    by_contra ps
    exact not_both (by omega) f.c.noB ds (lk.trans ne) (by omega)
      (f.lay.ip.mono (erase_subset _ _)) f.lay.iq full ⟨p,mem_erase.mpr ⟨ps,hp⟩,xp⟩ tq
  obtain ⟨p,hp,xp⟩ := tp
  have hs : s ∈ P := only p hp xp ▸ hp
  have xs : B.Adj x s := only p hp xp ▸ xp
  have same (q) (hq : q ∈ Q) (xq : B.Adj x q)
      (r) (hr : r ∈ Q) (sr : B.Adj s r) : q = r := by
    by_contra qr
    have path := alternate_same (m := l-1) (by omega) ds.symm (by omega) (by omega)
      (fun u hu v hv => (full v hv u hu).symm) hq hr qr
    have ox : x ∉ Q ∪ P.erase s := by
      simp [disjoint_left.mp f.pj.symm hx,disjoint_left.mp f.qj.symm hx]
    have os : s ∉ insert x (Q ∪ P.erase s) := by simp [sq,xs.ne.symm]
    apply f.c.noB
    rw [show 2*l+1 = 2*(l-1)+1+1+1 by omega]
    exact ((path.prepend ox xq).prepend os xs.symm).close (by omega) sr.symm
  obtain ⟨b,hb,xb⟩ := tq
  have unique (r) (hr : r ∈ Q) (sr : B.Adj s r) : r = b := (same b hb xb r hr sr).symm
  rcases green_cross_obstruction hk f (by omega) (by omega) hx hs xs unique with gp | gq
  · exact .inl (.inr ⟨degree_le_one only,gp⟩)
  obtain ⟨r,hr,sr⟩ := live.left hs
  exact .inr (.inr ⟨degree_le_one (s := r) (fun q hq xq => same q hq xq r hr sr),gq⟩)

lemma Board.good_either (f : Board R B G k m t l P Q J) (hk : 3 ≤ k)
    (np : k+1 ≤ P.card) (nq : k+1 ≤ Q.card) {s : V} (l : Live B P Q s)
    (x : V) (hx : x ∈ J) : Good B G P x ∨ Good B G Q x := by
  rcases zero_or_touch B P x with h | tp
  · exact .inl (.inl h)
  rcases zero_or_touch B Q x with h | tq
  · exact .inr (.inl h)
  by_cases hs : s ∈ Q
  · exact (good_of_touching_both hk f.flip nq np l.flip
      (disjoint_left.mp f.pq.symm hs) hx tq tp).symm
  exact good_of_touching_both hk f np nq l hs hx tp tq

private lemma good_side_of_cover (nj : 5*k ≤ J.card)
    (cover : ∀ x ∈ J, Good B G P x ∨ Good B G Q x) :
    5*k ≤ 2*(goodSet B G P J).card ∨ 5*k ≤ 2*(goodSet B G Q J).card := by
  have sub : J ⊆ goodSet B G P J ∪ goodSet B G Q J := by
    intro x hx
    exact mem_union.mpr ((cover x hx).imp
      (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Choose the side with enough designated rows before forming the heavy set. -/
lemma good_side_D1 (hk : 3 ≤ k) (f : Board R B G k m t l P Q J)
    (np : k+1 ≤ P.card) (nq : k+1 ≤ Q.card) (nj : 5*k ≤ J.card)
    {s : V} (l : Live B P Q s) :
    5*k ≤ 2*(goodSet B G P J).card ∨ 5*k ≤ 2*(goodSet B G Q J).card :=
  good_side_of_cover nj (f.good_either hk np nq l)

/-- After removing a universal center, each vertex misses at least one
of the two remaining cliques in blue. -/
lemma good_side_D2 {k l : ℕ} {B G : SimpleGraph V} {A Q J : Finset V}
    (hl : 2 ≤ l) (lk : l ≤ k) (no : ¬ cycleGraph (2*l+1) ⊑ B)
    (ds : Disjoint A Q) (ia : IsIndep B A) (iq : IsIndep B Q)
    (na : k ≤ A.card) (nq : k ≤ Q.card) (nj : 5*k ≤ J.card)
    (full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q) :
    5*k ≤ 2*(goodSet B G A J).card ∨ 5*k ≤ 2*(goodSet B G Q J).card := by
  apply good_side_of_cover nj
  intro x _
  rcases zero_or_touch B A x with h | ta
  · exact .inl (.inl h)
  rcases zero_or_touch B Q x with h | tq
  · exact .inr (.inl h)
  exact (not_both hl no ds (lk.trans na) (lk.trans nq) ia iq full ta tq).elim

end OffDiagOdd.Bridge
