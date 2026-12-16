module

public import OffDiagTrilogy.C11Tables
public import OffDiagTrilogy.C11CertBase

@[expose] public section

open SimpleGraph
namespace C11Extremal
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def secondary (r : ℕ) : ℕ := 36 + (r-12) + 5*(29-r) + F0 (r-12)

theorem secondary_table : [25,26,27,28,29].map secondary = [120,120,121,123,126] := by decide

theorem secondary_le (r : ℕ) (lo : 25 ≤ r) (hi : r ≤ 29) : secondary r ≤ F0 r := by
  exact (by decide : ∀ i : Fin 30, 25 ≤ i.val → secondary i.val ≤ F0 i.val) ⟨r,by omega⟩ lo

theorem F0_envelope (r : ℕ) (lo : 13 ≤ r) (hi : r ≤ 29) :
    F0 r + 66 ≤ 9*r ∧ (F0 r + 66 = 9*r → r = 13) := by
  have H : ∀ i : Fin 30, 13 ≤ i.val →
      F0 i.val + 66 ≤ 9*i.val ∧ (F0 i.val + 66 = 9*i.val → i.val = 13) := by decide
  exact H ⟨r,by omega⟩ lo

/-- Completing the square in the sum and difference of the two side sizes
gives an upper bound even when we drop the nonpositive mixed term. -/
theorem dense_arithmetic (a b x y r : ℕ)
    (hb : 6 ≤ b) (ba : b ≤ a) (lo : 13 ≤ r) (hi : r ≤ 29)
    (total : a + b + x + y + r = 41) :
    a*b + (41-a-b) + 9*(x+y) + F0 r ≤ 260 + x*y := by
  have h : a*b + 84 ≤ 10*(a+b) := by
    nlinarith [show 12 ≤ a+b by omega, show a+b ≤ 28 by omega,
      Nat.mul_le_mul (show 12 ≤ a+b by omega) (show 0 ≤ 28-(a+b) by omega),
      sq_nonneg ((a:ℤ) - b), show (0:ℤ) ≤ (a + (b:ℤ) - 12) * (28 - a - b) from
        mul_nonneg (by omega) (by omega)]
  have := (F0_envelope r lo hi).1
  omega

theorem dense_sharp (a b x y r : ℕ)
    (hb : 6 ≤ b) (ba : b ≤ a) (x0 : a = 6 → x = 0) (y0 : b = 6 → y = 0)
    (lo : 13 ≤ r) (hi : r ≤ 29) (total : a + b + x + y + r = 41) :
    a*b + (41-a-b) + 9*(x+y) + F0 r = 260 + x*y ↔
      a = 14 ∧ b = 14 ∧ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have env := F0_envelope r lo hi
    have hp : 10*(a+b) ≤ a*b + 84 := by omega
    have hz : a = b := by
      by_contra hn
      have ip : (0:ℤ) < ((a:ℤ) - b)^2 := sq_pos_of_ne_zero (by omega)
      have iq : (0:ℤ) ≤ (a + (b:ℤ) - 12) * (28 - a - b) := mul_nonneg (by omega) (by omega)
      have ir : 10*((a:ℤ)+b) ≤ (a:ℤ)*b + 84 := by exact_mod_cast hp
      nlinarith
    subst a
    have : b = 6 ∨ b = 14 := by
      by_contra! h'
      nlinarith [show 7 ≤ b by omega, show b ≤ 13 by omega]
    rcases this with rfl | rfl
    · have : F0 29 = 160 := by decide
      simp only [x0 rfl, y0 rfl, show r = 29 by omega, this] at h
      omega
    · omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rw [show r = 13 by omega]
    decide

/-- The two lower bounds on X, with the certified upper bound on h inserted. -/
def need (t n : ℕ) : ℕ :=
  max ((d t - 2)*n - 2*chordCap n) (M t + 1 - n - M (t-n) - chordCap n)

theorem first_pass (t n : ℕ) (lt : 21 ≤ t) (ht : t ≤ 41)
    (ln : 13 ≤ n) (nt : n ≤ t) (odd : n%2 = 1) :
    need t n ≤ (t-n)*exteriorCap n ↔ (n = 13 ∧ 22 ≤ t) ∨ (n = 15 ∧ 31 ≤ t) := by
  have H : ∀ i j : Fin 42, 21 ≤ i.val → 13 ≤ j.val → j.val ≤ i.val → j.val%2 = 1 →
      (need i.val j.val ≤ (i.val-j.val)*exteriorCap j.val ↔
        (j.val = 13 ∧ 22 ≤ i.val) ∨ (j.val = 15 ∧ 31 ≤ i.val)) := by decide +kernel
  exact H ⟨t,by omega⟩ ⟨n,by omega⟩ lt ln nt odd

theorem second_pass (t n : ℕ) (lt : 21 ≤ t) (ht : t ≤ 41) (hn : n = 13 ∨ n = 15) :
    2*(t-n)+4 < need t n ∧ (need t n ≤ 4*(t-n) ↔ n = 13 ∧ 34 ≤ t) := by
  have H : ∀ i : Fin 42, 21 ≤ i.val → ∀ j : Fin 16, j.val = 13 ∨ j.val = 15 →
      2*(i.val-j.val)+4 < need i.val j.val ∧
        (need i.val j.val ≤ 4*(i.val-j.val) ↔ j.val = 13 ∧ 34 ≤ i.val) := by decide +kernel
  exact H ⟨t,by omega⟩ lt ⟨n,by omega⟩ hn

theorem final_pass (t : ℕ) (lo : 34 ≤ t) (hi : t ≤ 41) :
    14 + 3*(t-13) ≤ need t 13 ∧
    2 + 4*(t-13) < (d t-2)*2 + need t 13 ∧
    6 + 4*(t-13) < (d t-2)*5 + need t 13 := by
  have H : ∀ i : Fin 42, 34 ≤ i.val →
      14 + 3*(i.val-13) ≤ need i.val 13 ∧
      2 + 4*(i.val-13) < (d i.val-2)*2 + need i.val 13 ∧
      6 + 4*(i.val-13) < (d i.val-2)*5 + need i.val 13 := by decide
  exact H ⟨t,by omega⟩ lo

end C11Extremal
