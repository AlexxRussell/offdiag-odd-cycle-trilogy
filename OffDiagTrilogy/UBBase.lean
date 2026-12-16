module

public import OffDiagTrilogy.UniversalStability3k1

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace UniformBridge

/-- The certified segment uses vertex count. This interface uses edge count. -/
abbrev HasSimplePathIn {V : Type} (G : SimpleGraph V) (S : Finset V) (n : ℕ) (u v : V) :=
  C11Stability.CorePath.Segment G S (n + 1) u v

/-- `S` is an independent set in `F`. -/
def IsIndep {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ F.Adj u v

/-- `S` is a clique in `F`. -/
def IsCliqueSet {V : Type} (F : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v

/-- All `G`-edges between `P` and `Q` form a star centered at some `s ∈ P ∪ Q`. -/
def CrossEdgesFormStar {V : Type} (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  ∃ s : V, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s

variable {V : Type} {R B G : SimpleGraph V}

section Basic
variable {U Q Y : Finset V}

lemma pickOutside {T F : Finset V} (h : F.card < T.card) :
    ∃ x ∈ T, x ∉ F := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ F).card by
    have := le_card_sdiff F T
    omega)
  exact ⟨x, mem_sdiff.mp hx⟩

lemma pickOne {T : Finset V} (h : 2 ≤ T.card) (a : V) :
    ∃ b ∈ T, b ≠ a := by
  obtain ⟨x,hx,hxa⟩ := pickOutside (T := T) (F := {a}) (by rw [card_singleton]; omega)
  exact ⟨x,hx, by simpa using hxa⟩

lemma pickTwo {T : Finset V} (h : 3 ≤ T.card) (a b : V) :
    ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
  obtain ⟨x,hx,hxa⟩ := pickOutside (T := T) (F := {a,b}) (by
    have := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at this
    omega)
  exact ⟨x,hx, by simpa using hxa⟩

lemma exists_two_distinct {C D : Finset V} (h : 2 ≤ C.card) (k : 2 ≤ D.card) :
    ∃ a ∈ C, ∃ b ∈ D, a ≠ b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb,hba⟩ := pickOne k a
  exact ⟨a,ha,b,hb,hba.symm⟩

def AlphaBound (R : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ I : Finset V, IsIndep R I → I.card ≤ m

lemma IsIndep.mono (h : IsIndep R U) (sub : Y ⊆ U) : IsIndep R Y :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma IsCliqueSet.mono (h : IsCliqueSet R U) (sub : Y ⊆ U) : IsCliqueSet R Y :=
  fun u hu v hv => h u (sub hu) v (sub hv)

lemma indep_union (hu : IsIndep R U) (hy : IsIndep R Y)
    (cross : ∀ u ∈ U, ∀ y ∈ Y, ¬ R.Adj u y) : IsIndep R (U ∪ Y) := by
  intro x hx y hy' e
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy' with h | h
  · exact hu x hx y h e
  · exact cross x hx y h e
  · exact cross y h x hx e.symm
  · exact hy x hx y h e

lemma apart {x y : V} (ds : Disjoint U Q) (hx : x ∈ U) (hy : y ∈ Q) : x ≠ y :=
  fun e => disjoint_left.mp ds hx (e.symm ▸ hy)

lemma diff_disjoint (U Y : Finset V) : Disjoint (U \ Y) Y :=
  disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2

end Basic

section Stability
variable {P Q : Finset V} {k m : ℕ}

structure Layout (B G : SimpleGraph V) (P Q : Finset V) : Prop where
  ip : IsIndep B P
  iq : IsIndep B Q
  cp : IsCliqueSet G P
  cq : IsCliqueSet G Q
  star : CrossEdgesFormStar G P Q

lemma Layout.flip (h : Layout B G P Q) : Layout B G Q P := by
  obtain ⟨s,hs,e⟩ := h.star
  exact ⟨h.iq,h.ip,h.cq,h.cp,s,by rwa [union_comm],
    fun q hq p hp a => (e p hp q hq a.symm).symm⟩

/-- Data invariant under permutations of the three colors. -/
structure Colors (R B G : SimpleGraph V) (k m : ℕ) : Prop where
  noR : ¬ cycleGraph (2*k+1) ⊑ R
  noB : ¬ cycleGraph (2*k+1) ⊑ B
  noG : ¬ cycleGraph (2*k+1) ⊑ G
  maxR : AlphaBound R m
  maxB : AlphaBound B m
  maxG : AlphaBound G m
  cover : ∀ x y, x ≠ y → R.Adj x y ∨ B.Adj x y ∨ G.Adj x y
  rb : ∀ x y, ¬ (R.Adj x y ∧ B.Adj x y)
  rg : ∀ x y, ¬ (R.Adj x y ∧ G.Adj x y)
  bg : ∀ x y, ¬ (B.Adj x y ∧ G.Adj x y)

lemma Colors.swap (c : Colors R B G k m) : Colors R G B k m :=
  ⟨c.noR,c.noG,c.noB,c.maxR,c.maxG,c.maxB,
   fun x y ne => (c.cover x y ne).imp_right Or.symm,c.rg,c.rb,fun x y e => c.bg x y e.symm⟩

lemma Colors.red (c : Colors R B G k m) {x y : V} (ne : x ≠ y)
    (nb : ¬ B.Adj x y) (ng : ¬ G.Adj x y) : R.Adj x y :=
  (c.cover x y ne).resolve_right (not_or.mpr ⟨nb,ng⟩)

/-- The two stable parts and the remaining vertices. -/
structure Frame (R B G : SimpleGraph V) (k m : ℕ) (P Q J : Finset V) : Prop where
  c : Colors R B G k m
  pq : Disjoint P Q
  pj : Disjoint P J
  qj : Disjoint Q J
  size : P.card + Q.card = m
  total : m + J.card = 8*k+1
  red : IsIndep R (P ∪ Q)
  lay : Layout B G P Q

variable {J : Finset V}

lemma Frame.flip (f : Frame R B G k m P Q J) : Frame R B G k m Q P J :=
  ⟨f.c,f.pq.symm,f.qj,f.pj,by rw [add_comm,f.size],f.total,by rw [union_comm]; exact f.red,
    f.lay.flip⟩

lemma Frame.cross (f : Frame R B G k m P Q J) (p) (hp : p ∈ P) (q) (hq : q ∈ Q) :
    B.Adj p q ∨ G.Adj p q :=
  (f.c.cover p q (apart f.pq hp hq)).resolve_left
    (f.red p (mem_union_left _ hp) q (mem_union_right _ hq))

lemma Frame.clean (f : Frame R B G k m P Q J) :
    ∃ s ∈ P ∪ Q, ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q := by
  obtain ⟨s,hs,h⟩ := f.lay.star
  exact ⟨s,hs,fun p hp q hq a b =>
    (f.cross p hp q hq).resolve_right fun e => (h p hp q hq e).elim a b⟩

lemma Frame.redQ (f : Frame R B G k m P Q J) : IsIndep R Q :=
  f.red.mono subset_union_right

end Stability

section Degrees
variable {A P Q Y : Finset V} {k m : ℕ}

lemma Colors.count (c : Colors R B G k m) {x : V} (hx : x ∉ A) :
    A.card ≤ (A.filter (R.Adj x)).card + (A.filter (B.Adj x)).card +
      (A.filter (G.Adj x)).card := by
  have sub : A ⊆ A.filter (R.Adj x) ∪ A.filter (B.Adj x) ∪ A.filter (G.Adj x) := by
    intro a ha
    have h := c.cover x a (fun e => hx (e.symm ▸ ha))
    simp only [mem_union,mem_filter,ha,true_and]
    exact (or_assoc).mpr h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

lemma Colors.count_two (c : Colors R B G k m) (ds : Disjoint Q Y)
    (ind : IsIndep B (Q ∪ Y)) (y) (hy : y ∈ Y) :
    Q.card ≤ (Q.filter (R.Adj y)).card + (Q.filter (G.Adj y)).card := by
  have h := c.count (disjoint_left.mp ds.symm hy)
  have e : Q.filter (B.Adj y) = ∅ := by
    ext x
    simp only [notMem_empty,iff_false,mem_filter]
    exact fun he => ind y (mem_union_right _ hy) x (mem_union_left _ he.1) he.2
  rw [e,card_empty,add_zero] at h
  exact h

noncomputable def heavy (B : SimpleGraph V) (A J : Finset V) :=
  J.filter (fun x => 2 ≤ (A.filter (B.Adj x)).card)

lemma heavy_sub (B : SimpleGraph V) (P J : Finset V) : heavy B P J ⊆ J :=
  filter_subset _ _

lemma light {x : V} (h : x ∈ Y \ heavy R A Y) : (A.filter (R.Adj x)).card ≤ 1 := by
  simp only [heavy,mem_sdiff,mem_filter] at h
  by_contra! big
  exact h.2 ⟨h.1,big⟩

/-- A designated helper either has no blue neighbors, or has at most one
blue neighbor and no green neighbor in the anchor. -/
def Good (B G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  (A.filter (B.Adj x)).card = 0 ∨
    (A.filter (B.Adj x)).card ≤ 1 ∧ (A.filter (G.Adj x)).card = 0

noncomputable def goodSet (B G : SimpleGraph V) (A J : Finset V) :=
  J.filter (Good B G A)

lemma Good.light {x : V} (h : Good B G P x) : (P.filter (B.Adj x)).card ≤ 1 :=
  h.elim (fun e => by omega) And.left

end Degrees

end UniformBridge
