module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

open SimpleGraph
namespace C11Extremal

/-- The hereditary sequence of §4.1. The additive formulas are used on 0..41. -/
def M (t : ℕ) : ℕ :=
  if t ≤ 10 then t.choose 2
  else if t ≤ 19 then 45 + (t-9).choose 2
  else if t ≤ 24 then 91 + 7*(t-20)
  else if t ≤ 28 then 119 + 8*(t-24)
  else if t ≤ 36 then 151 + 9*(t-28)
  else 223 + 10*(t-36)

def d (t : ℕ) : ℕ :=
  if t ≤ 24 then 8 else if t ≤ 28 then 9 else if t ≤ 36 then 10 else 11

/-- Only the part up to 24 is an unrestricted extremal estimate. -/
def F0 (t : ℕ) : ℕ :=
  if t ≤ 19 then M t else if t ≤ 24 then t*t/4 else M t

def Late (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ S : VS, 21 ≤ S.card → S.card ≤ 41 → ¬ HasC G S 11 → LongOdd G S →
    (∀ v ∈ S, d S.card ≤ deg G S v) →
    (∀ T ⊆ S, T.card < S.card → edges G T ≤ M T.card) → edges G S ≤ M S.card

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem M_values : (List.range 42).map M =
    [0,0,1,3,6,10,15,21,28,36,45,46,48,51,55,60,66,73,81,90,91,98,105,112,119,
     127,135,143,151,160,169,178,187,196,205,214,223,233,243,253,263,273] := by decide

theorem M_mono {a b : ℕ} (h : a ≤ b) (hi : b ≤ 41) : M a ≤ M b := by
  have hstep : ∀ i : Fin 41, M i.val ≤ M (i.val+1) := by decide
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (hstep ⟨b, by omega⟩)

theorem M_small (t : ℕ) (hi : t ≤ 10) : t * (t-1) ≤ 2 * M t := by
  exact (by decide : ∀ i : Fin 11, i.val * (i.val-1) ≤ 2 * M i.val) ⟨t, by omega⟩

theorem F0_small (t : ℕ) (hi : t ≤ 10) : t * (t-1) ≤ 2 * F0 t := by
  simpa [F0, show t ≤ 19 by omega] using M_small t hi

theorem M_cut (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : a+b-1 ≤ 41) :
    M a + M b ≤ M (a+b-1) := by
  have H : ∀ i j : Fin 41, 2 ≤ i.val → 2 ≤ j.val → i.val+j.val-1 ≤ 41 →
      M i.val + M j.val ≤ M (i.val+j.val-1) := by decide +kernel
  exact H ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb hi

theorem F0_cut (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : a+b-1 ≤ 24) :
    F0 a + F0 b ≤ F0 (a+b-1) := by
  have H : ∀ i j : Fin 24, 2 ≤ i.val → 2 ≤ j.val → i.val+j.val-1 ≤ 24 →
      F0 i.val + F0 j.val ≤ F0 (i.val+j.val-1) := by decide +kernel
  exact H ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb hi

theorem M_peel (t : ℕ) (lo : 21 ≤ t) (hi : t ≤ 41) :
    M t + 1 = M (t-1) + d t := by
  have H : ∀ i : Fin 42, 21 ≤ i.val → M i.val + 1 = M (i.val-1) + d i.val := by decide
  exact H ⟨t,by omega⟩ lo

theorem d_range (t : ℕ) (lo : 21 ≤ t) (hi : t ≤ 41) : 8 ≤ d t ∧ 2*d t ≤ t := by
  unfold d
  split_ifs <;> omega

theorem M_base (t : ℕ) (lo : 11 ≤ t) (hi : t ≤ 20) :
    (t-1)^2/4+1 ≤ M t ∧ 2*t+18 ≤ M t ∧ 5*t-15 ≤ M t := by
  have H : ∀ i : Fin 21, 11 ≤ i.val →
      (i.val-1)^2/4+1 ≤ M i.val ∧ 2*i.val+18 ≤ M i.val ∧ 5*i.val-15 ≤ M i.val := by decide
  exact H ⟨t,by omega⟩ lo

theorem F0_base (t : ℕ) (lo : 11 ≤ t) (hi : t ≤ 24) :
    (t-1)^2/4+1 ≤ F0 t ∧ 2*t+18 ≤ F0 t ∧ 5*t-15 ≤ F0 t ∧ t*t/4 ≤ F0 t := by
  have H : ∀ i : Fin 25, 11 ≤ i.val → (i.val-1)^2/4+1 ≤ F0 i.val ∧
      2*i.val+18 ≤ F0 i.val ∧ 5*i.val-15 ≤ F0 i.val ∧ i.val*i.val/4 ≤ F0 i.val := by decide
  exact H ⟨t,by omega⟩ lo

end C11Extremal
