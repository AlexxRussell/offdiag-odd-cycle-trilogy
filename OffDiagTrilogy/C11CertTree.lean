module

public import OffDiagTrilogy.C11CertCycle

@[expose] public section

/-! A witness-carrying tree. A split tests membership of an edge. On the positive
branch each blocked candidate comes with a forbidden simple cycle drawn only from
the rim, previously selected edges and that candidate. -/

open SimpleGraph Finset
namespace C11Extremal.Cert
set_option maxHeartbeats 1500000

def key (n a b : ℕ) : ℕ := min a b * n + max a b

def rim (n a b : ℕ) : Bool := (a+1)%n == b || (b+1)%n == a

def adjTest (n : ℕ) (selected : List ℕ) (a b : ℕ) : Bool :=
  rim n a b || selected.contains (key n a b)

/-- The low six bits give the length, then six bits per vertex. -/
def decode (w : ℕ) : List ℕ :=
  (List.range (w &&& 63)).map fun i => (w >>> (6*(i+1))) &&& 63

abbrev Blocks := List (ℕ × ℕ)

def witnesses (n : ℕ) (t : List ℕ) (b : Blocks) : Bool :=
  b.all fun p => checkCycle n n (adjTest n (p.1 :: t)) (decode p.2)

def bits : Blocks → ℕ
  | [] => 0
  | p :: ps => (1 <<< p.1) ||| bits ps

theorem bits_sound {b : Blocks} {i : ℕ} (h : (bits b).testBit i = true) :
    ∃ w, (i,w) ∈ b := by
  induction b with
  | nil => simp [bits] at h
  | cons p ps ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have hi : i = p.1 := by
        rw [Nat.testBit_shiftLeft] at h
        simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        omega
      exact ⟨p.2, by simp [hi]⟩
    · obtain ⟨w,hw⟩ := ih h
      exact ⟨w,List.mem_cons_of_mem p hw⟩

inductive Tree where
  | leaf
  | fork (i : ℕ) (blocked : Blocks) (yes no : Tree)

def remove (xs : List ℕ) (i : ℕ) (b : Blocks) : List ℕ :=
  xs.filter fun j => j != i && !(bits b).testBit j

def replay (n h : ℕ) (t xs : List ℕ) : Tree → Bool
  | .leaf => t.length + xs.length ≤ h
  | .fork i b y z =>
    witnesses n (i :: t) b &&
    replay n h (i :: t) (remove xs i b) y &&
    replay n h t (xs.filter (· != i)) z

def Safe (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ t : List ℕ, (∀ i ∈ t, i ∈ A) → ∀ L, checkCycle n n (adjTest n t) L = true → False

theorem witnesses_sound {n : ℕ} {A : Finset ℕ} {t : List ℕ} {b : Blocks}
    (safe : Safe n A) (ht : ∀ j ∈ t, j ∈ A)
    (ok : witnesses n t b = true) {i : ℕ} (hi : i ∈ A) : (bits b).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨w,hw⟩ := bits_sound h
  refine safe (i :: t) ?_ (decode w) (List.all_eq_true.mp ok (i,w) hw)
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hi
  · exact ht _ hj

theorem replay_sound {n h : ℕ} {A : Finset ℕ} (safe : Safe n A)
    {tr : Tree} {t xs : List ℕ} (ht : ∀ j ∈ t, j ∈ A)
    (hc : ∀ j ∈ A, j ∈ t ∨ j ∈ xs) (ok : replay n h t xs tr = true) : A.card ≤ h := by
  induction tr generalizing t xs with
  | leaf =>
    have hl : A ⊆ (t ++ xs).toFinset := by
      intro j hj
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hc _ hj))
    have hm := (card_le_card hl).trans (List.toFinset_card_le _)
    rw [List.length_append] at hm
    exact hm.trans (of_decide_eq_true ok)
  | fork i b y z ihy ihz =>
    rw [replay, Bool.and_eq_true, Bool.and_eq_true] at ok
    by_cases hi : i ∈ A
    · have hti : ∀ j ∈ i :: t, j ∈ A := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact ht _ hj
      refine ihy hti ?_ ok.1.2
      intro j hj
      rcases hc j hj with h | h
      · exact .inl (List.mem_cons_of_mem i h)
      by_cases he : j = i
      · exact .inl (by simp [he])
      exact .inr (List.mem_filter.mpr ⟨h,by simp [he, witnesses_sound safe hti ok.1.1 hj]⟩)
    · refine ihz ht ?_ ok.2
      intro j hj
      have he : j ≠ i := by rintro rfl; contradiction
      exact (hc j hj).imp_right fun h => List.mem_filter.mpr ⟨h,by simp [he]⟩

def evenArc (n a b : ℕ) : ℕ := if (b-a)%2 = 0 then b-a else n-(b-a)

def available (n d : ℕ) : List ℕ :=
  (List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if a < b ∧ d ≤ evenArc n a b ∧ evenArc n a b ≤ 8 then some (key n a b) else none

def rooted (n d : ℕ) (b : Blocks) (tr : Tree) : Bool :=
  witnesses n [d] b && replay n (chordCap n) [d] (remove (available n d) d b) tr

def Covered (n d : ℕ) : Prop := ∃ b tr, rooted n d b tr = true

theorem rooted_sound {n d : ℕ} {A : Finset ℕ} (safe : Safe n A) (hd : d ∈ A)
    (ha : ∀ i ∈ A, i ∈ available n d) (ok : Covered n d) : A.card ≤ chordCap n := by
  obtain ⟨b,tr,ok⟩ := ok
  rw [rooted, Bool.and_eq_true] at ok
  have hs : ∀ j ∈ [d], j ∈ A := by simpa using hd
  refine replay_sound safe hs ?_ ok.2
  intro j hj
  by_cases he : j = d
  · exact .inl (by simp [he])
  exact .inr (List.mem_filter.mpr ⟨ha _ hj,by simp [he,witnesses_sound safe hs ok.1 hj]⟩)

end C11Extremal.Cert
