module

public import OffDiagTrilogy.UBBase

@[expose] public section

open SimpleGraph Finset C11Stability.CorePath
open scoped Classical

namespace UniformBridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J Y : Finset V} {k m : ℕ}

/-- The crossing is complete away from the center. If present, the center
retains a blue neighbor in the specified opposite part. -/
structure Live (B : SimpleGraph V) (P Q : Finset V) (s : V) : Prop where
  core : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q
  left : s ∈ P → ∃ q ∈ Q, B.Adj s q
  right : s ∈ Q → ∃ p ∈ P, B.Adj p s

lemma Live.flip {s : V} (l : Live B P Q s) : Live B Q P s :=
  ⟨fun q hq p hp a b => (l.core p hp q hq b a).symm,
   fun h => by obtain ⟨p,hp,e⟩ := l.right h; exact ⟨p,hp,e.symm⟩,
   fun h => by obtain ⟨q,hq,e⟩ := l.left h; exact ⟨q,hq,e.symm⟩⟩

lemma Live.complete (na : 0 < A.card) (nq : 0 < Q.card)
    (full : ∀ a ∈ A, ∀ q ∈ Q, B.Adj a q) : ∃ s, Live B A Q s := by
  obtain ⟨a,ha⟩ := card_pos.mp na
  obtain ⟨q,hq⟩ := card_pos.mp nq
  exact ⟨a,fun p hp r hr _ _ => full p hp r hr,fun _ => ⟨q,hq,full a ha q hq⟩,
    fun h => ⟨a,ha,full a ha a h⟩⟩

private lemma Live.full {s : V} (l : Live B A Q s) :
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
private lemma Live.avoids_core {s : V} (l : Live B A Q s)
    (hk : 4 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ B)
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card)
    {x q : V} (hx : x ∈ heavy B A J) (hq : q ∈ Q.erase s) : ¬ B.Adj x q := by
  intro e
  obtain ⟨a,ha,xa⟩ := heavy_attachment hx s
  have path := alternate (by omega) (ds.mono (erase_subset s A) (erase_subset s Q))
    (core_size na s) (core_size nq s) l.full ha hq
  have hj := heavy_sub B A J hx
  have out : x ∉ A.erase s ∪ Q.erase s := by
    simp [disjoint_left.mp da.symm hj,disjoint_left.mp dq.symm hj]
  exact no ((path.prepend out xa).close (by omega) e.symm)

lemma Live.separate {s : V} (l : Live B A Q s) (hk : 4 ≤ k)
    (no : ¬ cycleGraph (2*k+1) ⊑ B)
    (ds : Disjoint A Q) (da : Disjoint A J) (dq : Disjoint Q J)
    (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card) :
    Disjoint (heavy B Q J) (heavy B A J) := by
  refine disjoint_left.mpr ?_
  intro x hq ha
  obtain ⟨q,hq',xq⟩ := heavy_attachment hq s
  exact l.avoids_core hk no ds da dq na nq ha hq' xq

/-- When the first endpoint is the center, start with its surviving edge
and complete the path in the full crossing. -/
private lemma Live.anchor_path {s : V} (l : Live B A Q s) (hk : 4 ≤ k)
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
      l.flip.full qd hb
    have out : s ∉ Q.erase s ∪ A.erase s := by simp
    apply (path.prepend out sq).mono
    rw [union_comm (Q.erase s)]
    exact insert_subset (mem_union_left _ ha) sub
  · exact (alternate_same (m := k-1) (by omega) d (by omega) (by omega)
      l.full (mem_erase.mpr ⟨h,ha⟩) hb ab).mono sub

/-- Restore the center in `Q` using its neighbor in the initial anchor.
Its neighbor may be lost when columns are subsequently removed. -/
lemma star_extension (hk : 4 ≤ k) (no : ¬ cycleGraph (2*k+1) ⊑ R)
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
    have path := l.anchor_path hk ds na nq ha' hb ab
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
    · exact l.avoids_core hk no ds da dq na nq hx (mem_erase.mpr ⟨h,hq⟩) e.symm

lemma Frame.heavy_indep (f : Frame R B G k m P Q J) (hk : 4 ≤ k) (ap : A ⊆ P)
    (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card) {s : V} (l : Live B A Q s) :
    IsIndep B (Q ∪ heavy B A J) :=
  star_extension hk f.c.noB (f.pq.mono_left ap) (f.pj.mono_left ap) f.qj na nq
    f.lay.iq s l.core l.left l.right

lemma Frame.bound (f : Frame R B G k m P Q J) (sub : Y ⊆ J)
    (ind : IsIndep B (Q ∪ Y)) : Y.card ≤ P.card := by
  have h := f.c.maxB _ ind
  rw [card_union_of_disjoint (f.qj.mono_right sub)] at h
  have := f.size
  omega

theorem blue_heavy_indep_and_bound (hk : 4 ≤ k) (f : Frame R B G k m P Q J)
    (ap : A ⊆ P) (na : k+1 ≤ A.card) (nq : k+1 ≤ Q.card)
    {s : V} (l : Live B A Q s) :
    IsIndep B (Q ∪ heavy B A J) ∧ (heavy B A J).card ≤ P.card := by
  have ind := f.heavy_indep hk ap na nq l
  exact ⟨ind,f.bound (heavy_sub B A J) ind⟩


end UniformBridge
