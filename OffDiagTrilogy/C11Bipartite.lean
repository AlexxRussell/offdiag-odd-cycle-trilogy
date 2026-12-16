module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

/-! Row and column deletion bounds for bipartite subgraphs without a dense seed. -/
open SimpleGraph Finset
namespace C11Extremal
set_option maxHeartbeats 2000000

section Deletion
variable {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {A B : Finset W} {k : ℕ}

/-- Each edge survives the deletion of all but one of the rows. -/
theorem erase_row_sum (A B : Finset W) (ha : 1 ≤ A.card) :
    ∑ x ∈ A, crossEdges G (A.erase x) B = crossEdges G A B * (A.card - 1) := by
  have h (x : W) (hx : x ∈ A) :
      crossEdges G (A.erase x) B + deg G B x = crossEdges G A B := by
    rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg]
    exact sum_erase_add _ _ hx
  have s := sum_congr (s₁ := A) (s₂ := A) rfl h
  rw [sum_add_distrib, sum_const, smul_eq_mul] at s
  have c : ∑ x ∈ A, deg G B x = crossEdges G A B := (crossEdges_eq_sum_deg G A B).symm
  rw [c] at s
  apply Nat.add_right_cancel (m := crossEdges G A B)
  rw [s, Nat.mul_comm A.card, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]

theorem erase_row_floor (ha : 2 ≤ A.card)
    (h : ∀ x ∈ A, crossEdges G (A.erase x) B ≤ k) :
    crossEdges G A B ≤ A.card * k / (A.card - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega), ← erase_row_sum G A B (by omega)]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

theorem erase_col_floor (hb : 2 ≤ B.card)
    (h : ∀ y ∈ B, crossEdges G A (B.erase y) ≤ k) :
    crossEdges G A B ≤ B.card * k / (B.card - 1) := by
  rw [crossEdges_comm]
  exact erase_row_floor G hb fun y hy => (crossEdges_comm G _ _).le.trans (h y hy)
end Deletion

/-- Upper bounds for the 6 through 15 row and column counts.
Every entry is checked against its predecessors in `z32_step`. -/
def zRows : List (List ℕ) :=
  [[31, 36, 41, 46, 51, 56, 61, 66, 71, 76],
   [36, 42, 47, 52, 57, 62, 67, 72, 77, 82],
   [41, 47, 53, 59, 65, 70, 76, 82, 88, 93],
   [46, 52, 59, 66, 73, 78, 85, 92, 99, 104],
   [51, 57, 65, 73, 81, 86, 93, 100, 107, 114],
   [56, 62, 70, 78, 86, 94, 102, 110, 117, 125],
   [61, 67, 76, 85, 93, 102, 111, 120, 127, 136],
   [66, 72, 82, 92, 100, 110, 120, 130, 137, 146],
   [71, 77, 88, 99, 107, 117, 127, 137, 147, 157],
   [76, 82, 93, 104, 114, 125, 136, 146, 157, 168]]

def z32 (a b : ℕ) : ℕ :=
  if a < 6 ∨ b < 6 then a * b
  else ((zRows[a - 6]?.getD [])[b - 6]?.getD 0)

theorem z32_six : z32 6 6 = 31 := by decide
theorem z32_fifteen : z32 15 15 = 168 := by decide

theorem z32_step (a b : ℕ) (ha : a ≤ 15) (hb : b ≤ 15) :
    z32 a b = (if a < 6 ∨ b < 6 then a * b else if a = 6 ∧ b = 6 then 31
      else min (a * z32 (a - 1) b / (a - 1)) (b * z32 a (b - 1) / (b - 1))) := by
  have check : ((List.range 16).all fun i => (List.range 16).all fun j =>
      decide (z32 i j = (if i < 6 ∨ j < 6 then i * j else if i = 6 ∧ j = 6 then 31
        else min (i * z32 (i - 1) j / (i - 1)) (j * z32 i (j - 1) / (j - 1))))) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at check
  exact check a (by omega) b (by omega)

variable {G : Graph} [DecidableRel G.Adj] {S A B : VS}

/-- No assumptions about edges outside the two chosen parts are needed. -/
theorem crossEdges_le_z32 (hs : SeedFree G S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (hd : Disjoint A B) (ia : Ind G A) (ib : Ind G B)
    (ha : A.card ≤ 15) (hb : B.card ≤ 15) :
    crossEdges G A B ≤ z32 A.card B.card := by
  induction n : A.card + B.card using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    rw [z32_step _ _ ha hb]
    split
    · exact crossEdges_le_card_mul_card G _ _
    split
    · rename_i eq
      exact Nat.le_of_not_gt fun h => hs A asub B bsub ⟨hd,eq.1,eq.2,ia,ib,h⟩
    apply le_min
    · apply erase_row_floor G (by omega)
      intro x hx
      have hsub := erase_subset x A
      have he := card_erase_of_mem hx
      rw [← he]
      exact ih _ (by omega) (hsub.trans asub) bsub (hd.mono_left hsub)
        (fun _ hu _ hv => ia _ (hsub hu) _ (hsub hv)) ib (by omega) hb rfl
    · apply erase_col_floor G (by omega)
      intro y hy
      have hsub := erase_subset y B
      have he := card_erase_of_mem hy
      rw [← he]
      exact ih _ (by omega) asub (hsub.trans bsub) (hd.mono_right hsub)
        ia (fun _ hu _ hv => ib _ (hsub hu) _ (hsub hv)) ha (by omega) rfl

end C11Extremal
