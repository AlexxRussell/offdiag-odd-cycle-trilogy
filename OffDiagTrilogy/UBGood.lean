module

public import OffDiagTrilogy.UBBlue

@[expose] public section

open SimpleGraph Finset
open C11Stability.CorePath C11Stability.Exterior
open scoped Classical

namespace UniformBridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J : Finset V} {k m : ℕ}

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
lemma green_cross_obstruction (hk : 4 ≤ k) (f : Frame R B G k m P Q J)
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
private lemma good_of_touching_both (hk : 4 ≤ k) (f : Frame R B G k m P Q J)
    (np : k+1 ≤ P.card) (nq : k+1 ≤ Q.card) {s x : V}
    (l : Live B P Q s) (sq : s ∉ Q) (hx : x ∈ J)
    (tp : Touch B P x) (tq : Touch B Q x) : Good B G P x ∨ Good B G Q x := by
  have ds := f.pq.mono_left (erase_subset s P)
  have ne : k ≤ (P.erase s).card :=
    le_trans (by omega : k ≤ P.card - 1) pred_card_le_card_erase
  have full (p) (hp : p ∈ P.erase s) (q) (hq : q ∈ Q) : B.Adj p q :=
    l.core p (mem_of_mem_erase hp) q hq (mem_erase.mp hp).1 (fun e => sq (e ▸ hq))
  have only (p) (hp : p ∈ P) (xp : B.Adj x p) : p = s := by
    by_contra ps
    exact C11Stability.Exterior.not_both (by omega) f.c.noB ds ne (by omega)
      (f.lay.ip.mono (erase_subset _ _)) f.lay.iq full ⟨p,mem_erase.mpr ⟨ps,hp⟩,xp⟩ tq
  obtain ⟨p,hp,xp⟩ := tp
  have hs : s ∈ P := only p hp xp ▸ hp
  have xs : B.Adj x s := only p hp xp ▸ xp
  have same (q) (hq : q ∈ Q) (xq : B.Adj x q)
      (r) (hr : r ∈ Q) (sr : B.Adj s r) : q = r := by
    by_contra qr
    have path := alternate_same (m := k-1) (by omega) ds.symm (by omega) (by omega)
      (fun u hu v hv => (full v hv u hu).symm) hq hr qr
    have ox : x ∉ Q ∪ P.erase s := by
      simp [disjoint_left.mp f.pj.symm hx,disjoint_left.mp f.qj.symm hx]
    have os : s ∉ insert x (Q ∪ P.erase s) := by simp [sq,xs.ne.symm]
    apply f.c.noB
    rw [show 2*k+1 = 2*(k-1)+1+1+1 by omega]
    exact ((path.prepend ox xq).prepend os xs.symm).close (by omega) sr.symm
  obtain ⟨b,hb,xb⟩ := tq
  have unique (r) (hr : r ∈ Q) (sr : B.Adj s r) : r = b := (same b hb xb r hr sr).symm
  rcases green_cross_obstruction hk f (by omega) (by omega) hx hs xs unique with gp | gq
  · exact .inl (.inr ⟨degree_le_one only,gp⟩)
  obtain ⟨r,hr,sr⟩ := l.left hs
  exact .inr (.inr ⟨degree_le_one (s := r) (fun q hq xq => same q hq xq r hr sr),gq⟩)

lemma Frame.good_either (f : Frame R B G k m P Q J) (hk : 4 ≤ k)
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
lemma good_side_D1 (hk : 4 ≤ k) (f : Frame R B G k m P Q J)
    (np : k+1 ≤ P.card) (nq : k+1 ≤ Q.card) (nj : 5*k ≤ J.card)
    {s : V} (l : Live B P Q s) :
    5*k ≤ 2*(goodSet B G P J).card ∨ 5*k ≤ 2*(goodSet B G Q J).card :=
  good_side_of_cover nj (f.good_either hk np nq l)

/-- After removing a universal center, each vertex misses at least one
of the two remaining cliques in blue. -/
lemma good_side_D2 {k : ℕ} {B G : SimpleGraph V} {A Q J : Finset V}
    (hk : 4 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ B)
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
  exact (C11Stability.Exterior.not_both (by omega) no ds na nq ia iq full ta tq).elim


end UniformBridge
