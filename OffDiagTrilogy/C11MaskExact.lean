module

public import OffDiagTrilogy.C11MaskSafety

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Local
open Cert
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {A B : Lab}

private theorem next_mem {i j : ℕ} (hi : i < 15) (hj : j < 15)
    (e : model 13 A B 13 13 i j = true) : j ∈ next A B i := by
  by_cases a : i < 13 <;> by_cases b : j < 13
  · simp only [model,a,b,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
    simp only [next,a,↓reduceIte,List.mem_append,List.mem_cons]
    omega
  · have p : j = 13 ∨ j = 14 := by omega
    rcases p with rfl|rfl <;> simp [model,a] at e <;> simp [next,a,e]
  · simp [model,a,b] at e
    simpa [next,a] using e
  · simp [model,a,b] at e

private theorem avoid_sound {s : ℕ} (hs : s < 15) (L : Lab) (v seen : ℕ)
    (ok : links 15 (model 13 A B 13 13) s (v::L) seen = true) :
    avoid (next A B) s L.length v (seen ||| (1 <<< v)) = false := by
  induction L generalizing v seen with
  | nil =>
    simp only [links,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp [avoid,next_mem ok.1.1 hs ok.2]
  | cons w ws ih =>
    rw [links] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ok.2.2
    rw [links.eq_def] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    apply Bool.eq_false_iff.mpr
    intro t
    rw [List.length_cons,avoid] at t
    have q := List.all_eq_true.mp t w (next_mem ok.1.1 h.1.1 ok.2.1)
    simp [h.1.2,ih w _ ok.2.2] at q

theorem safePair_sound (h : safePair A B = true) : compatible A B := by
  intro L
  apply Bool.eq_false_iff.mpr
  intro t
  cases L with
  | nil => simp [checkCycle] at t
  | cons a L =>
    simp only [checkCycle,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.length_cons] at t
    have ha : a < 15 := by
      have e := t.2
      rw [links.eq_def] at e
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      exact e.1.1
    have fail := avoid_sound ha L a 0 t.2
    have run := List.all_eq_true.mp h a (List.mem_range.mpr ha)
    rw [show L.length = 10 by omega, Nat.zero_or] at fail
    exact Bool.false_ne_true (fail.symm.trans run)

private theorem lift_check {i j : ℕ} (hi : i ∈ B) (hj : j ∈ B)
    (L : Lab) (s seen : ℕ) (h : links 15 (model 13 A [i,j] 13 13) s L seen = true) :
    links 15 (model 13 A B 13 13) s L seen = true := by
  have mono (u v : ℕ) : model 13 A [i,j] 13 13 u v = true → model 13 A B 13 13 u v = true := by
    unfold model
    simp only [beq_iff_eq]
    split_ifs <;> simp <;> grind
  induction L generalizing seen with
  | nil => exact h
  | cons a L ih =>
    cases L with
    | nil =>
      rw [links,Bool.and_eq_true] at h ⊢
      exact ⟨h.1,mono _ _ h.2⟩
    | cons b L =>
      rw [links] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1,mono _ _ h.2.1,ih _ h.2.2⟩

theorem partner_iff (r : Row) (hr : r ∈ fours) (B : Lab) (size : B.toFinset.card = 4)
    (rng : ∀ i ∈ B, i < 13) :
    compatible r.A B ↔ ∃ T ∈ r.partners, T.toFinset = B.toFinset := by
  have check := check4
  simp only [fourValid,Bool.and_eq_true] at check
  have chk := List.all_eq_true.mp check.1.2 r hr
  simp only [smallCheck,Bool.and_eq_true] at chk
  constructor
  · intro valid
    have pairs (i : ℕ) (hi : i ∈ B.toFinset) (j : ℕ) (hj : j ∈ B.toFinset) (_ : i < j) :
        (!(blocked r.deny i j)) = true := by
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨⟨a,b,L⟩,hp,he⟩ := List.any_eq_true.mp h
      have w := List.all_eq_true.mp chk.1.1.1 (a,b,L) hp
      have e : a ∈ B ∧ b ∈ B := by
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
        simp only [List.mem_toFinset] at hi hj
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
      have z := valid L
      simp only [checkCycle,Bool.and_eq_true] at w
      have impossible : checkCycle 13 15 (model 13 r.A B 13 13) L = true := by
        simp only [checkCycle,Bool.and_eq_true]
        exact ⟨w.1,lift_check e.1 e.2 L _ _ w.2⟩
      exact Bool.false_ne_true (z.symm.trans impossible)
    obtain ⟨T,nd,eq,p⟩ := explore_sound pairs (by simp) (by simp)
      (fun i hi => .inr (List.mem_range.mpr (rng _ (List.mem_toFinset.mp hi))))
      (by simp) List.pairwise_lt_range chk.1.1.2
    rw [← eq,List.toFinset_card_of_nodup nd] at size
    simp only [size,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at p
    exact ⟨T,p,eq⟩
  · rintro ⟨T,hT,e⟩
    have eq : model 13 r.A B 13 13 = model 13 r.A T 13 13 := by
      have c (i : ℕ) : B.contains i = T.contains i := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem,← List.mem_toFinset,e]
      funext i j
      unfold model
      split_ifs <;> simp only [c]
    unfold compatible
    rw [eq]
    exact safePair_sound (List.all_eq_true.mp (List.all_eq_true.mp allSafe _ hr) _ hT)

theorem exact_counts :
    fours.map (fun r => (r.partners.map List.toFinset).toFinset.card) =
      [22,4,2,0,5,3,0,3,0,0] ∧
    ∀ r ∈ fours, ∀ T ∈ r.partners, T.toFinset.card = 4 ∧ ∀ i ∈ T, i < 13 := by decide +kernel

theorem test_profile :
    (large13.length, large15.length) = (6, 3) ∧
    (fours.head?.map (fun r => (r.partners.filter straight).length)) = some 5 ∧
    tests.map (fun t => (t.far,charge t - 2*(places t).card)) =
      [([6,10],2),([5,6,7,8,9],6),([8,9,10,11,12],6)] := by decide +kernel

end C11Extremal.Local
