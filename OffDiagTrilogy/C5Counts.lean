module

public import OffDiagTrilogy.C5Local

@[expose] public section

namespace OffDiagOdd.C5

/-- Degree d, r isolated neighbors, i oriented edges inside the neighborhood.
Outside the closed neighborhood, b,f,c count vertices with at least two, one,
and zero links back. The first group contributes x links. The last has
independence number at most p. -/
structure Counts (n k d r i b f c p x : ℕ) : Prop where
  total : d + b + f + c + 1 = n
  iso : r ≤ d
  edges : i ≤ 2*(d-r)
  small : d ≤ r+2 → i ≤ d-r
  links : x ≤ b * max 2 r
  first : 2*r + d + 3*p ≤ 3*k
  second : 3*b + f + 3 ≤ 3*k
  zero : p = 0 → c = 0
  one : p = 1 → c ≤ 4
  two : p = 2 → c ≤ 8

variable {n k d r i b f c p x : ℕ}

lemma Counts.coarse (h : Counts n k d r i b f c p x) :
    d+i+x+f+3*r ≤ 3*d + max (3*(k-1)+r) (k*r) := by
  obtain ⟨_,rd,ei,_,xb,_,bf,_⟩ := h
  by_cases hr : r ≤ 3
  · have u := Nat.mul_le_mul_left b (show max 2 r ≤ 3 by omega)
    omega
  · rw [max_eq_right (by omega : 2 ≤ r)] at xb
    have u := Nat.mul_le_mul_left (k-1-b) (show 3 ≤ r by omega)
    have v := congrArg (· * r) (show k-1-b+b+1=k by omega)
    simp only [Nat.add_mul, one_mul] at v
    omega

private lemma tangent (d m : ℕ) : (2*m+1)*d ≤ d*d + m*(m+1) := by
  rcases le_or_gt d m with h|h
  · nlinarith
  · nlinarith

private lemma twice (a b : ℕ) : 2*a*b ≤ a^2 + b^2 := by
  rcases le_total a b with h|h <;> nlinarith

set_option maxHeartbeats 800000 in
/-- Complete the square in d. When both d and r are large, the last
layer has independence number at most two. Its size bound forces
b + r ≤ 5a - 1, so we can instead complete the square in b - r. -/
lemma Counts.general {a : ℕ} (ha : 4 ≤ a)
    (h : Counts (8*a+1) (3*a) d r i b f c p x) :
    (6*a-3)*d + (d+i+x+f) ≤ d*d + (18*a*(a-1) + 4*(5-a)) := by
  have coarse := h.coarse
  obtain ⟨ht,hrd,he,_,hx,hp,hb,hz,ho,hw⟩ := h
  have sq : 6*a*d ≤ d*d + 9*a*a := by linarith only [twice (3*a) d]
  have hd : d-r+r = d := by omega
  have mul : (6*a-3)*d + 3*d = 6*a*d := by rw [← Nat.add_mul]; congr 1; omega
  have off : 18*a*(a-1) + 18*a = 18*a*a := by
    rw [← Nat.mul_succ]; congr 1; omega
  rcases max_choice (3*(3*a-1)+r) (3*a*r) with e|e <;> rw [e] at coarse
  · nlinarith [show 3*a-1 ≤ 3*a by omega]
  by_cases small : r+4 ≤ 3*a
  · nlinarith [Nat.mul_le_mul_left (3*a-3) small,
      congrArg (· * (r+4)) (show 3*a-3+3 = 3*a by omega),
      congrArg (· * (3*a)) (show 3*a-3+3 = 3*a by omega)]
  by_cases low : d+3 ≤ 3*a
  · have eq : r+3 = 3*a := by omega
    have dr : r = d := by omega
    nlinarith
  have pc : p ≤ 2 := by omega
  have sum : b+r+1 ≤ 5*a := by omega
  rw [max_eq_right (by omega : 2 ≤ r)] at hx
  have bd : 4*(b*r+9*a) + 24*a ≤ 12*b+8*r+12+25*a*a := by
    have t := Nat.mul_self_le_mul_self (show b+r-5 ≤ 5*a-6 by omega)
    have m : b+r-5+5 = b+r := by omega
    have j : 5*a-6+6 = 5*a := by omega
    linarith only [t,congrArg (· ^ 2) m,congrArg (· ^ 2) j,twice (b+1) r,m,j]
  have u : 48*a ≤ 11*a*a + 16*(5-a) := by
    by_cases h4 : a = 4
    · subst a; decide
    · nlinarith [show 5 ≤ a by omega]
  nlinarith

/-- When two rows do not intersect, at least r links are missing, apart
from an isolated edge in the neighborhood. -/
def Loss (d r b x : ℕ) : Prop :=
  x+r ≤ b*r+2 ∧ (d = r ∨ d = r+3 → x+r ≤ b*r)

/-- The first integer above the local bound needed at order 25. -/
def High (d i x f : ℕ) := d*d+104 ≤ 14*d + (d+i+x+f)

lemma start25 (h : Counts 25 9 d r i b f c p x) (hi : High d i x f) :
    6 ≤ r ∧ r ≤ 9 := by
  have := h.coarse
  have := tangent d 8
  have := h.first
  have := h.iso
  unfold High at hi
  omega

set_option maxHeartbeats 1500000 in
lemma Counts.overlap (h : Counts 25 9 d r i b f c p x) (hi : High d i x f) :
    ¬ Loss d r b x := by
  obtain ⟨lo,up⟩ := start25 h hi
  have := tangent d 6
  have := tangent d 8
  have := tangent d 10
  have := tangent d 12
  obtain ⟨ht,hrd,he,hs,hx,hp,hb,hz,ho,hw⟩ := h
  unfold High at hi
  unfold Loss
  interval_cases r <;> omega

/-- The remaining possibilities at order 25, grouped by the number of
vertices with at least two links. The quantity a counts twice the edges
incident with the closed neighborhood. -/
private def Cases (a b c f p : ℕ) : Prop :=
  (b = 5 ∧ c ≤ 3 ∧ 8 ≤ f ∧ f ≤ 9 ∧ p ≤ 1 ∧ a ≤ 114) ∨
  (b = 6 ∧ f = 6 ∧ c ≤ 4 ∧ p ≤ 1 ∧ a ≤ 124) ∨
  (b = 6 ∧ f = 6 ∧ c = 5 ∧ p ≤ 2 ∧ a ≤ 110) ∨
  (b = 7 ∧ f = 3 ∧ c = 4 ∧ p ≤ 1 ∧ a ≤ 130) ∨
  (b = 7 ∧ f = 3 ∧ c = 5 ∧ p ≤ 2 ∧ a ≤ 114) ∨
  (b = 7 ∧ f = 2 ∧ c = 6 ∧ p ≤ 2 ∧ a ≤ 112) ∨
  (b = 7 ∧ f+c = 10 ∧ p ≤ 2 ∧ a ≤ 118) ∨
  (b = 8 ∧ 7 ≤ c ∧ p ≤ 2)

set_option maxHeartbeats 3000000 in
private lemma cases25 (h : Counts 25 9 d r i b f c p x) (hi : High d i x f) :
    Cases (2*d+i+2*x+2*f) b c f p := by
  obtain ⟨lo,up⟩ := start25 h hi
  have := tangent d 6
  have := tangent d 8
  have := tangent d 10
  have := tangent d 12
  obtain ⟨ht,hrd,he,hs,hx,hp,hb,hz,ho,hw⟩ := h
  rw [max_eq_right (by omega : 2 ≤ r)] at hx
  unfold High at hi
  have small : 5 ≤ b ∧ b ≤ 8 := by interval_cases r <;> omega
  obtain ⟨blo,bhi⟩ := small
  interval_cases b
  · left; interval_cases r <;> omega
  · by_cases s : c ≤ 4
    · right; left; interval_cases r <;> omega
    · right; right; left; interval_cases r <;> omega
  · right; right; right
    by_cases s : c ≤ 4
    · left; interval_cases r <;> omega
    right
    by_cases s' : c = 5
    · left; interval_cases r <;> omega
    right
    by_cases s'' : c = 6
    · left; interval_cases r <;> omega
    right; left; interval_cases r <;> omega
  · iterate 7 right
    interval_cases r <;> omega

/-- w vertices see at least two of the b rows and j see exactly one.
The t untouched vertices have independence number at most 8-b. -/
structure Tail (b c f p m : ℕ) (w j t : ℕ) : Prop where
  split : t+w+j = f+c
  cap : 3*w+j ≤ 3*p
  zero : b = 8 → t = 0
  one : b = 7 → t ≤ 4
  two : b = 6 → t ≤ 8
  cost : m ≤ 2*(w*b+j+f+c*(4*(8-b)-f)) + c*(c-1)
  tight : b = 7 → t = 4 → m ≤ 2*(w*b+j) + 4*(w+j) + 12

set_option maxHeartbeats 1000000 in
lemma Counts.order25 {w j t m : ℕ} (h : Counts 25 9 d r i b f c p x)
    (hi : High d i x f) (u : Tail b c f p m w j t) :
    2*d+i+2*x+2*f+m ≤ 182 := by
  obtain ⟨sp,ca,ze,on,tw,cost,tight⟩ := u
  rcases cases25 h hi with
    ⟨rfl,hc,hf,fu,_,_⟩ | ⟨rfl,rfl,hc,_,_⟩ | ⟨rfl,rfl,rfl,_,_⟩ |
    ⟨rfl,rfl,rfl,_,_⟩ | ⟨rfl,rfl,rfl,_,_⟩ | ⟨rfl,rfl,rfl,_,_⟩ |
    ⟨rfl,_,_,_⟩ | ⟨rfl,_,_⟩
  · interval_cases c <;> interval_cases f <;> norm_num at cost <;> omega
  · interval_cases c <;> norm_num at cost <;> omega
  all_goals
    norm_num at cost tight
    by_cases wh : w = 0 <;> omega

end OffDiagOdd.C5
