module

public import Mathlib

@[expose] public section

/-! # The sparse branch on 33 vertices

All counts are on subsets of one ambient graph. The three interfaces below
separate the circumference theorem and the two finite classifications.
-/
namespace R3C9BranchB

open SimpleGraph
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

/-! ## Path and counting infrastructure shared with Branch A -/
/-- Simple path of `k` edges (`k + 1` distinct vertices) inside `S : Finset V` from `u` to `v`. -/
def HasSimplePathIn {V : Type} (G : SimpleGraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : Fin (k + 1) → V,
    Function.Injective f ∧
    (∀ i : Fin (k + 1), f i ∈ S) ∧
    f 0 = u ∧
    f ⟨k, Nat.lt_succ_self k⟩ = v ∧
    ∀ i : Fin k, G.Adj (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

lemma hasSimplePathIn_symm {V : Type} {G : SimpleGraph V} {S : Finset V} {k : ℕ} {u v : V}
    (h : HasSimplePathIn G S k u v) : HasSimplePathIn G S k v u := by
  obtain ⟨f, hinj, hmem, h0, hk, hadj⟩ := h
  let g : Fin (k + 1) → V := fun i => f ⟨k - i.val, by omega⟩
  refine ⟨g, ?_, fun i => hmem _, ?_, ?_, ?_⟩
  · intro a b hab
    have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · simpa [g] using hk
  · simpa [g] using h0
  · intro i
    have hi := hadj ⟨k - 1 - i.val, by omega⟩
    have h1 : (⟨(k - 1 - i.val) + 1, by omega⟩ : Fin (k + 1)) = ⟨k - i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨k - 1 - i.val, by omega⟩ : Fin (k + 1)) = ⟨k - (i.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    dsimp only [g]
    rw [← h1, ← h2]
    exact hi.symm

lemma hasSimplePathIn_mono {V : Type} {G : SimpleGraph V} {S T : Finset V} {k : ℕ} {u v : V}
    (hsub : S ⊆ T) (h : HasSimplePathIn G S k u v) : HasSimplePathIn G T k u v := by
  obtain ⟨f, hinj, hmem, h0, hk, hadj⟩ := h
  exact ⟨f, hinj, fun i => hsub (hmem i), h0, hk, hadj⟩

/-- Extend a simple `k`-edge path in `S` by prepending one vertex `x ∉ S` adjacent to `u`. -/
lemma hasSimplePathIn_cons {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    {x u v : V} (hx : x ∉ S) (hxu : G.Adj x u) (hp : HasSimplePathIn G S k u v) :
    HasSimplePathIn G (insert x S) (k + 1) x v := by
  obtain ⟨f, hinj, hmem, h0, hk, hadj⟩ := hp
  let g : Fin (k + 2) → V := fun i =>
    if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩
  refine ⟨g, ?_, ?_, by simp [g], ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hx
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hx
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · intro i; dsimp [g]
    split_ifs
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hmem _)
  · dsimp [g]; simp [hk]
  · intro i
    by_cases hi0 : i.val = 0
    · simp only [g, hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have : (⟨0 + 1 - 1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by dsimp)
      rw [this, h0]; exact hxu
    · simp only [g, hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have h2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨(i.val - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2]; exact hadj ⟨i.val - 1, by omega⟩

/-- Helper: build `cycleGraph 9 ⊑ G` from 9 distinct vertices `f : Fin 9 → V` with consecutive edges. -/
lemma mkCopyCycle9 {V : Type} {G : SimpleGraph V} (f : Fin 9 → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin 9, G.Adj (f i) (f (i + 1))) :
    cycleGraph 9 ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj] at hab
  rcases hab with h1 | h2
  · have hb : a = b + 1 := by
      have : a - b + b = 1 + b := congrArg (· + b) h1
      simpa [sub_add_cancel, add_comm] using this
    subst hb; exact (hadj b).symm
  · have ha : b = a + 1 := by
      have : b - a + a = 1 + a := congrArg (· + a) h2
      simpa [sub_add_cancel, add_comm] using this
    subst ha; exact hadj a

/-- Close a 7-edge path in `S` between `u, v` with an external vertex `w ∉ S` into a `C_9`! -/
lemma cycle9_of_ext1_path7 {V : Type} {G : SimpleGraph V} {S : Finset V} {w u v : V}
    (hw : w ∉ S) (hwu : G.Adj w u) (hwv : G.Adj w v) (hp : HasSimplePathIn G S 7 u v) :
    cycleGraph 9 ⊑ G := by
  obtain ⟨f, hinj, hmem, h0, h7, hadj⟩ := hp
  let g : Fin 9 → V := fun i =>
    if h : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
  apply mkCopyCycle9 g
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hw
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hw
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · intro i
    by_cases hi0 : i.val = 0
    · have hi1 : (i + 1 : Fin 9).val = 1 := by
        have h : i = 0 := Fin.ext hi0; subst h; decide
      have hne1 : ¬ ((i + 1 : Fin 9).val = 0) := by omega
      simp only [g, hi0, hne1, ↓reduceDIte]
      have : (⟨(i + 1 : Fin 9).val - 1, by omega⟩ : Fin 8) = 0 := Fin.ext (by dsimp; omega)
      rw [this, h0]; exact hwu
    · by_cases hi8 : i.val = 8
      · have hi1 : (i + 1 : Fin 9).val = 0 := by
          have h : i = 8 := Fin.ext hi8; subst h; decide
        simp only [g, hi0, hi1, ↓reduceDIte]
        have : (⟨i.val - 1, by omega⟩ : Fin 8) = ⟨7, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, h7]; exact hwv.symm
      · have hi1 : (i + 1 : Fin 9).val = i.val + 1 := by
          change (i.val + 1) % 9 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
        have hne1 : ¬ ((i + 1 : Fin 9).val = 0) := by omega
        simp only [g, hi0, hne1, ↓reduceDIte]
        have h2 : (⟨(i + 1 : Fin 9).val - 1, by omega⟩ : Fin 8) = ⟨(i.val - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2]; exact hadj ⟨i.val - 1, by omega⟩

/-- Close a 6-edge path in `S` between `u, v` with an external edge `x ~ y` (`x, y ∉ S`, `x ~ u`, `y ~ v`) into a `C_9`! -/
lemma cycle9_of_ext2_path6 {V : Type} {G : SimpleGraph V} {S : Finset V} {x y u v : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : G.Adj x y) (hxu : G.Adj x u) (hyv : G.Adj y v)
    (hp : HasSimplePathIn G S 6 u v) :
    cycleGraph 9 ⊑ G := by
  have hne_xy : x ≠ y := fun h => G.loopless.irrefl _ (h ▸ hxy)
  obtain ⟨f, hinj, hmem, h0, h6, hadj⟩ := hp
  let g : Fin 9 → V := fun i =>
    if h0' : i.val = 0 then y
    else if h1' : i.val = 1 then x
    else f ⟨i.val - 2, by omega⟩
  apply mkCopyCycle9 g
  · intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · by_cases hb1 : b.val = 1
      · simp only [g, ha0, hb1, ↓reduceDIte] at hab; exact absurd hab.symm hne_xy
      · simp only [g, ha0, hb0, hb1, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hy
    · by_cases ha1 : a.val = 1
      · simp only [g, hb0, ha1, ↓reduceDIte] at hab; exact absurd hab hne_xy
      · simp only [g, ha0, hb0, ha1, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hy
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (ha1.trans hb1.symm)
      · simp only [g, hb0, ha1, hb1, one_ne_zero, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hx
      · simp only [g, ha0, ha1, hb1, one_ne_zero, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hx
      · simp only [g, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
        have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · intro i
    by_cases hi0 : i.val = 0
    · have hi1 : (i + 1 : Fin 9).val = 1 := by have h : i = 0 := Fin.ext hi0; subst h; decide
      simp only [g, hi0, hi1, one_ne_zero, ↓reduceDIte]; exact hxy.symm
    · by_cases hi1 : i.val = 1
      · have hin : (i + 1 : Fin 9).val = 2 := by have h : i = 1 := Fin.ext hi1; subst h; decide
        have hne0 : ¬ ((i + 1 : Fin 9).val = 0) := by omega
        have hne1 : ¬ ((i + 1 : Fin 9).val = 1) := by omega
        simp only [g, hi1, one_ne_zero, hne0, hne1, ↓reduceDIte]
        have : (⟨(i + 1 : Fin 9).val - 2, by omega⟩ : Fin 7) = 0 := Fin.ext (by dsimp; omega)
        rw [this, h0]; exact hxu
      · by_cases hi8 : i.val = 8
        · have hin : (i + 1 : Fin 9).val = 0 := by have h : i = 8 := Fin.ext hi8; subst h; decide
          simp only [g, hi0, hi1, hin, ↓reduceDIte]
          have : (⟨i.val - 2, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, h6]; exact hyv.symm
        · have hin : (i + 1 : Fin 9).val = i.val + 1 := by
            change (i.val + 1) % 9 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
          have hne0 : ¬ ((i + 1 : Fin 9).val = 0) := by omega
          have hne1 : ¬ ((i + 1 : Fin 9).val = 1) := by omega
          simp only [g, hi0, hi1, hne0, hne1, ↓reduceDIte]
          have h2 : (⟨(i + 1 : Fin 9).val - 2, by omega⟩ : Fin 7) = ⟨(i.val - 2) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2]; exact hadj ⟨i.val - 2, by omega⟩

/-! ### Section 3.1: Path-Preserving Expansion Lemma -/

/-- A bipartite core `(P, Q)` with guaranteed simple paths inside `P ∪ Q` of all even lengths
    in `[L, 6]` (same side) and odd lengths in `[L + 1, 7]` (opposite sides). -/
structure CorePaths {V : Type} [DecidableEq V] (G : SimpleGraph V) (P Q : Finset V) (L : ℕ) : Prop where
  disj : Disjoint P Q
  indP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v
  indQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v
  sameP : ∀ k : ℕ, L ≤ k → k ≤ 6 → Even k → ∀ u ∈ P, ∀ v ∈ P, u ≠ v → HasSimplePathIn G (P ∪ Q) k u v
  sameQ : ∀ k : ℕ, L ≤ k → k ≤ 6 → Even k → ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → HasSimplePathIn G (P ∪ Q) k u v
  opp : ∀ k : ℕ, L + 1 ≤ k → k ≤ 7 → Odd k → ∀ u ∈ P, ∀ v ∈ Q, HasSimplePathIn G (P ∪ Q) k u v

/-- **Separation (Sec. 3.1):** If `L ≤ 6` (so length-7 opposite-side paths exist),
    NO vertex outside `P ∪ Q` can touch both `P` and `Q`! -/
theorem expand_core_separation {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 6)
    (hc : CorePaths G P Q L) {w : V} (hwP : w ∉ P) (hwQ : w ∉ Q)
    {p q : V} (hp : p ∈ P) (hq : q ∈ Q) :
    ¬ (G.Adj w p ∧ G.Adj w q) := by
  rintro ⟨hwp, hwq⟩
  have hwPQ : w ∉ P ∪ Q := by simp [hwP, hwQ]
  exact hno9 (cycle9_of_ext1_path7 hwPQ hwp hwq (hc.opp 7 (by omega) le_rfl (by decide) p hp q hq))

/-- **Independence (Sec. 3.1):** If `L ≤ 6` (so length-6 same-side paths exist),
    `X = {v ∉ P ∪ Q | d_P(v) ≥ 2}` and `Y = {v ∉ P ∪ Q | d_Q(v) ≥ 2}` are independent,
    disjoint, and `P⁺ = P ∪ Y`, `Q⁺ = Q ∪ X` are disjoint independent sets! -/
theorem expand_core_indep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 6) (hc : CorePaths G P Q L) :
    let X := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (P.filter (G.Adj v)).card)
    let Y := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (Q.filter (G.Adj v)).card)
    Disjoint (P ∪ Y) (Q ∪ X) ∧
    (∀ u ∈ P ∪ Y, ∀ v ∈ P ∪ Y, ¬ G.Adj u v) ∧
    (∀ u ∈ Q ∪ X, ∀ v ∈ Q ∪ X, ¬ G.Adj u v) := by
  intro X Y
  have hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ G.Adj x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂ h12
    have hx₁m := (Finset.mem_filter.mp hx₁).2
    have hx₂m := (Finset.mem_filter.mp hx₂).2
    obtain ⟨p₁, hp₁f⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (G.Adj x₁)).card)
    have hp₁ := (Finset.mem_filter.mp hp₁f).1; have hxp₁ := (Finset.mem_filter.mp hp₁f).2
    have h2ne : ((P.filter (G.Adj x₂)).erase p₁).Nonempty := by
      apply Finset.card_pos.mp
      by_cases hm : p₁ ∈ P.filter (G.Adj x₂)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨p₂, hp₂e⟩ := h2ne
    have hp₂ne : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂e).1
    have hp₂f := Finset.mem_of_mem_erase hp₂e
    have hp₂ := (Finset.mem_filter.mp hp₂f).1; have hxp₂ := (Finset.mem_filter.mp hp₂f).2
    exact hno9 (cycle9_of_ext2_path6 (by simp [hx₁m.1, hx₁m.2.1]) (by simp [hx₂m.1, hx₂m.2.1])
      h12 hxp₁ hxp₂ (hc.sameP 6 hL le_rfl (by decide) p₁ hp₁ p₂ hp₂ hp₂ne.symm))
  have hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ G.Adj y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ h12
    have hy₁m := (Finset.mem_filter.mp hy₁).2
    have hy₂m := (Finset.mem_filter.mp hy₂).2
    obtain ⟨q₁, hq₁f⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (G.Adj y₁)).card)
    have hq₁ := (Finset.mem_filter.mp hq₁f).1; have hyq₁ := (Finset.mem_filter.mp hq₁f).2
    have h2ne : ((Q.filter (G.Adj y₂)).erase q₁).Nonempty := by
      apply Finset.card_pos.mp
      by_cases hm : q₁ ∈ Q.filter (G.Adj y₂)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨q₂, hq₂e⟩ := h2ne
    have hq₂ne : q₂ ≠ q₁ := (Finset.mem_erase.mp hq₂e).1
    have hq₂f := Finset.mem_of_mem_erase hq₂e
    have hq₂ := (Finset.mem_filter.mp hq₂f).1; have hyq₂ := (Finset.mem_filter.mp hq₂f).2
    exact hno9 (cycle9_of_ext2_path6 (by simp [hy₁m.1, hy₁m.2.1]) (by simp [hy₂m.1, hy₂m.2.1])
      h12 hyq₁ hyq₂ (hc.sameQ 6 hL le_rfl (by decide) q₁ hq₁ q₂ hq₂ hq₂ne.symm))
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp hv1 with hvP | hvY
    · rcases Finset.mem_union.mp hv2 with hvQ | hvX
      · exact Finset.disjoint_left.mp hc.disj hvP hvQ
      · exact (Finset.mem_filter.mp hvX).2.1 hvP
    · rcases Finset.mem_union.mp hv2 with hvQ | hvX
      · exact (Finset.mem_filter.mp hvY).2.2.1 hvQ
      · have hYm := (Finset.mem_filter.mp hvY).2
        have hXm := (Finset.mem_filter.mp hvX).2
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (G.Adj v)).card)
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (G.Adj v)).card)
        exact expand_core_separation hno9 hL hc hYm.1 hYm.2.1
          (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
          ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huP | huY <;> rcases Finset.mem_union.mp hv with hvP | hvY
    · exact hc.indP u huP v hvP huv
    · have hYm := (Finset.mem_filter.mp hvY).2
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (G.Adj v)).card)
      exact expand_core_separation hno9 hL hc hYm.1 hYm.2.1 huP (Finset.mem_filter.mp hq).1
        ⟨huv.symm, (Finset.mem_filter.mp hq).2⟩
    · have hYm := (Finset.mem_filter.mp huY).2
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (G.Adj u)).card)
      exact expand_core_separation hno9 hL hc hYm.1 hYm.2.1 hvP (Finset.mem_filter.mp hq).1
        ⟨huv, (Finset.mem_filter.mp hq).2⟩
    · exact hYind u huY v hvY huv
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huQ | huX <;> rcases Finset.mem_union.mp hv with hvQ | hvX
    · exact hc.indQ u huQ v hvQ huv
    · have hXm := (Finset.mem_filter.mp hvX).2
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (G.Adj v)).card)
      exact expand_core_separation hno9 hL hc hXm.1 hXm.2.1 (Finset.mem_filter.mp hp).1 huQ
        ⟨(Finset.mem_filter.mp hp).2, huv.symm⟩
    · have hXm := (Finset.mem_filter.mp huX).2
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (G.Adj u)).card)
      exact expand_core_separation hno9 hL hc hXm.1 hXm.2.1 (Finset.mem_filter.mp hp).1 hvQ
        ⟨(Finset.mem_filter.mp hp).2, huv⟩
    · exact hXind u huX v hvX huv

/-- **Preservation of Paths (Sec. 3.1):** Expanding `(P, Q)` with `CorePaths G P Q L` (`L ≤ 4`)
    yields `CorePaths G (P ∪ Y) (Q ∪ X) (L + 2)`! -/
theorem expand_core_preserve_paths {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 4) (hc : CorePaths G P Q L) :
    let X := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (P.filter (G.Adj v)).card)
    let Y := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (Q.filter (G.Adj v)).card)
    CorePaths G (P ∪ Y) (Q ∪ X) (L + 2) := by
  intro X Y
  obtain ⟨hdisj', hindP', hindQ'⟩ := expand_core_indep hno9 (by omega) hc
  have hsubPQ : P ∪ Q ⊆ (P ∪ Y) ∪ (Q ∪ X) := by
    intro v hv; rcases Finset.mem_union.mp hv with h | h <;> simp [h]
  -- Helper: pick attachment in S avoiding a forbidden vertex w (when card ≥ 2)
  have hpick_ne : ∀ (S : Finset V) (x w : V), 2 ≤ (S.filter (G.Adj x)).card →
      ∃ s ∈ S, s ≠ w ∧ G.Adj x s := by
    intro S x w h2
    have hne : ((S.filter (G.Adj x)).erase w).Nonempty := by
      apply Finset.card_pos.mp
      by_cases hm : w ∈ S.filter (G.Adj x)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨s, hse⟩ := hne
    exact ⟨s, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hse)).1,
      (Finset.mem_erase.mp hse).1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hse)).2⟩
  -- Helper: prepend two distinct external vertices x, y ∉ S to a path of length k - 2 inside S
  have hboth_ext : ∀ {x y a b : V} {k : ℕ} (hk : 2 ≤ k),
      x ≠ y → x ∉ P ∪ Q → y ∉ P ∪ Q → G.Adj x a → G.Adj y b →
      HasSimplePathIn G (P ∪ Q) (k - 2) a b →
      x ∈ (P ∪ Y) ∪ (Q ∪ X) → y ∈ (P ∪ Y) ∪ (Q ∪ X) →
      HasSimplePathIn G ((P ∪ Y) ∪ (Q ∪ X)) k x y := by
    intro x y a b k hk hxy hxPQ hyPQ hxa hyb hp hxU hyU
    have h1 : HasSimplePathIn G (insert x (P ∪ Q)) (k - 2 + 1) x b :=
      hasSimplePathIn_cons hxPQ hxa hp
    have h2 : HasSimplePathIn G (insert y (insert x (P ∪ Q))) (k - 2 + 1 + 1) y x :=
      hasSimplePathIn_cons (by simp [hxy.symm, hyPQ]) hyb (hasSimplePathIn_symm h1)
    have hsub : insert y (insert x (P ∪ Q)) ⊆ (P ∪ Y) ∪ (Q ∪ X) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hyU
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hxU
        · exact hsubPQ hz2
    have heq : k - 2 + 1 + 1 = k := by omega
    rw [heq] at h2
    exact hasSimplePathIn_symm (hasSimplePathIn_mono hsub h2)
  -- Helper: prepend one external vertex x ∉ P ∪ Q to a path of length k - 1 inside P ∪ Q
  have hone_ext : ∀ {x a v : V} {k : ℕ} (hk : 1 ≤ k),
      x ∉ P ∪ Q → G.Adj x a → HasSimplePathIn G (P ∪ Q) (k - 1) a v →
      x ∈ (P ∪ Y) ∪ (Q ∪ X) → HasSimplePathIn G ((P ∪ Y) ∪ (Q ∪ X)) k x v := by
    intro x a v k hk hxPQ hxa hp hxU
    have h1 := hasSimplePathIn_cons hxPQ hxa hp
    have hsub : insert x (P ∪ Q) ⊆ (P ∪ Y) ∪ (Q ∪ X) := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1; exact hxU; exact hsubPQ hz1
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at h1
    exact hasSimplePathIn_mono hsub h1
  refine ⟨hdisj', hindP', hindQ', ?_, ?_, ?_⟩
  · -- sameP: even k ∈ [L+2, 6]
    intro k hkL hk6 hkeven u hu v hv huv
    have hodd1 : Odd (k - 1) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have heven2 : Even (k - 2) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rcases Finset.mem_union.mp hu with huP | huY <;> rcases Finset.mem_union.mp hv with hvP | hvY
    · exact hasSimplePathIn_mono hsubPQ (hc.sameP k (by omega) hk6 hkeven u huP v hvP huv)
    · have hYm := (Finset.mem_filter.mp hvY).2
      obtain ⟨q, hqQ, _, hvq⟩ := hpick_ne Q v u hYm.2.2
      exact hasSimplePathIn_symm (hone_ext (by omega) (by simp [hYm.1, hYm.2.1]) hvq
        (hasSimplePathIn_symm (hc.opp (k - 1) (by omega) (by omega) hodd1 u huP q hqQ)) (by simp [hvY]))
    · have hYm := (Finset.mem_filter.mp huY).2
      obtain ⟨q, hqQ, _, huq⟩ := hpick_ne Q u v hYm.2.2
      exact hone_ext (by omega) (by simp [hYm.1, hYm.2.1]) huq
        (hasSimplePathIn_symm (hc.opp (k - 1) (by omega) (by omega) hodd1 v hvP q hqQ)) (by simp [huY])
    · have huYm := (Finset.mem_filter.mp huY).2
      have hvYm := (Finset.mem_filter.mp hvY).2
      obtain ⟨q₁, hq₁Q, _, huq₁⟩ := hpick_ne Q u u huYm.2.2
      obtain ⟨q₂, hq₂Q, hq₂ne, hvq₂⟩ := hpick_ne Q v q₁ hvYm.2.2
      exact hboth_ext (by omega) huv (by simp [huYm.1, huYm.2.1]) (by simp [hvYm.1, hvYm.2.1])
        huq₁ hvq₂ (hc.sameQ (k - 2) (by omega) (by omega) heven2 q₁ hq₁Q q₂ hq₂Q hq₂ne.symm)
        (by simp [huY]) (by simp [hvY])
  · -- sameQ: even k ∈ [L+2, 6]
    intro k hkL hk6 hkeven u hu v hv huv
    have hodd1 : Odd (k - 1) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have heven2 : Even (k - 2) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rcases Finset.mem_union.mp hu with huQ | huX <;> rcases Finset.mem_union.mp hv with hvQ | hvX
    · exact hasSimplePathIn_mono hsubPQ (hc.sameQ k (by omega) hk6 hkeven u huQ v hvQ huv)
    · have hXm := (Finset.mem_filter.mp hvX).2
      obtain ⟨p, hpP, _, hvp⟩ := hpick_ne P v u hXm.2.2
      exact hasSimplePathIn_symm (hone_ext (by omega) (by simp [hXm.1, hXm.2.1]) hvp
        (hc.opp (k - 1) (by omega) (by omega) hodd1 p hpP u huQ) (by simp [hvX]))
    · have hXm := (Finset.mem_filter.mp huX).2
      obtain ⟨p, hpP, _, hup⟩ := hpick_ne P u v hXm.2.2
      exact hone_ext (by omega) (by simp [hXm.1, hXm.2.1]) hup
        (hc.opp (k - 1) (by omega) (by omega) hodd1 p hpP v hvQ) (by simp [huX])
    · have huXm := (Finset.mem_filter.mp huX).2
      have hvXm := (Finset.mem_filter.mp hvX).2
      obtain ⟨p₁, hp₁P, _, hup₁⟩ := hpick_ne P u u huXm.2.2
      obtain ⟨p₂, hp₂P, hp₂ne, hvp₂⟩ := hpick_ne P v p₁ hvXm.2.2
      exact hboth_ext (by omega) huv (by simp [huXm.1, huXm.2.1]) (by simp [hvXm.1, hvXm.2.1])
        hup₁ hvp₂ (hc.sameP (k - 2) (by omega) (by omega) heven2 p₁ hp₁P p₂ hp₂P hp₂ne.symm)
        (by simp [huX]) (by simp [hvX])
  · -- opp: odd k ∈ [L+3, 7]
    intro k hkL hk7 hkodd u hu v hv
    have heven1 : Even (k - 1) := by rcases hkodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hodd2 : Odd (k - 2) := by rcases hkodd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj' hu (h ▸ hv)
    rcases Finset.mem_union.mp hu with huP | huY <;> rcases Finset.mem_union.mp hv with hvQ | hvX
    · exact hasSimplePathIn_mono hsubPQ (hc.opp k (by omega) hk7 hkodd u huP v hvQ)
    · have hXm := (Finset.mem_filter.mp hvX).2
      obtain ⟨p, hpP, hpne, hvp⟩ := hpick_ne P v u hXm.2.2
      exact hasSimplePathIn_symm (hone_ext (by omega) (by simp [hXm.1, hXm.2.1]) hvp
        (hc.sameP (k - 1) (by omega) (by omega) heven1 p hpP u huP hpne) (by simp [hvX]))
    · have hYm := (Finset.mem_filter.mp huY).2
      obtain ⟨q, hqQ, hqne, huq⟩ := hpick_ne Q u v hYm.2.2
      exact hone_ext (by omega) (by simp [hYm.1, hYm.2.1]) huq
        (hc.sameQ (k - 1) (by omega) (by omega) heven1 q hqQ v hvQ hqne) (by simp [huY])
    · have huYm := (Finset.mem_filter.mp huY).2
      have hvXm := (Finset.mem_filter.mp hvX).2
      obtain ⟨q, hqQ, _, huq⟩ := hpick_ne Q u u huYm.2.2
      obtain ⟨p, hpP, _, hvp⟩ := hpick_ne P v v hvXm.2.2
      exact hboth_ext (by omega) huv (by simp [huYm.1, huYm.2.1]) (by simp [hvXm.1, hvXm.2.1])
        huq hvp (hasSimplePathIn_symm (hc.opp (k - 2) (by omega) (by omega) hodd2 p hpP q hqQ))
        (by simp [huY]) (by simp [hvX])

/-! ### Section 3.4: At Least Eleven Vertices Remain (`11 ≤ r`, Killing `(12, 12)` and `(12, 11)`) -/

/-- A `10`-vertex graph with `α(H) ≤ 1` is a complete graph `K_{10}`, hence contains `C_9`! -/
lemma cycle9_of_card10_alpha_le_1 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {Z : Finset V} (hZ10 : Z.card = 10)
    (halpha : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.Adj u v) :
    cycleGraph 9 ⊑ G := by
  have heq : Fintype.card {x // x ∈ Z} = 10 := by simpa using hZ10
  let e : Fin 10 ≃ {x // x ∈ Z} := (Fintype.equivFinOfCardEq heq).symm
  let f : Fin 9 → V := fun i => (e ⟨i.val, by omega⟩).val
  apply mkCopyCycle9 f
  · intro a b hab
    have := congrArg Fin.val (e.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext this
  · intro i
    apply halpha _ (e _).2 _ (e _).2
    intro h
    have h1 := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at h1
    have hne : ∀ j : Fin 9, j.val ≠ (j + 1 : Fin 9).val := by decide
    exact hne i h1

/-- **Section 3.4 Theorem (`remainder_ge_11`):**
    For any `C_9`-free graph `G` on `Fin 33` with `α(G) ≤ 12` and any core `(P, Q)` satisfying
    `CorePaths G P Q L` (`L ≤ 6`), the remainder `Z = univ \ (P ∪ Q)` has size **`11 ≤ Z.card`**!
    (In particular, `P.card + Q.card ≤ 22`, killing `(12, 12)` and `(12, 11)` immediately!) -/
theorem remainder_ge_11 {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    {P Q : Finset (Fin 33)} {L : ℕ} (hL : L ≤ 6) (hc : CorePaths G P Q L) :
    11 ≤ (Finset.univ \ (P ∪ Q)).card ∧ P.card + Q.card ≤ 22 := by
  let Z := Finset.univ \ (P ∪ Q)
  have hP12 : P.card ≤ 12 := halpha12 P hc.indP
  have hQ12 : Q.card ≤ 12 := halpha12 Q hc.indQ
  have hsum : P.card + Q.card + Z.card = 33 := by
    have h1 := Finset.card_union_of_disjoint (s := P ∪ Q) (t := Z) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hc.disj] at h1
    simpa using h1.symm
  -- Partition Z into Z_P (anticomplete to P) and Z_Q (anticomplete to Q) using Separation!
  let ZP := Z.filter (fun z => ∀ p ∈ P, ¬ G.Adj z p)
  let ZQ := Z.filter (fun z => ∃ p ∈ P, G.Adj z p)
  have hZQ_antiQ : ∀ z ∈ ZQ, ∀ q ∈ Q, ¬ G.Adj z q := by
    intro z hz q hq hzq
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
    obtain ⟨p, hpP, hzp⟩ := (Finset.mem_filter.mp hz).2
    have hzNP : z ∉ P := fun h => (Finset.mem_sdiff.mp hzZ).2 (Finset.mem_union_left _ h)
    have hzNQ : z ∉ Q := fun h => (Finset.mem_sdiff.mp hzZ).2 (Finset.mem_union_right _ h)
    exact expand_core_separation hno9 hL hc hzNP hzNQ hpP hq ⟨hzp, hzq⟩
  -- For any independent set I ⊆ Z, I.card ≤ (12 - P.card) + (12 - Q.card) = Z.card - 9!
  have halphaZ : ∀ I : Finset (Fin 33), I ⊆ Z → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      I.card + 9 ≤ Z.card := by
    intro I hIZ hIind
    let IP := I.filter (fun z => ∀ p ∈ P, ¬ G.Adj z p)
    let IQ := I.filter (fun z => ¬ (∀ p ∈ P, ¬ G.Adj z p))
    have hIpart : I.card = IP.card + IQ.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun z => ∀ p ∈ P, ¬ G.Adj z p)]
    have hIP_disj : Disjoint P IP := by
      rw [Finset.disjoint_left]; intro v hvP hvIP
      exact (Finset.mem_sdiff.mp (hIZ (Finset.mem_filter.mp hvIP).1)).2 (Finset.mem_union_left _ hvP)
    have hIP_ind : ∀ u ∈ P ∪ IP, ∀ v ∈ P ∪ IP, ¬ G.Adj u v := by
      intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huP | huI <;> rcases Finset.mem_union.mp hv with hvP | hvI
      · exact hc.indP u huP v hvP huv
      · exact (Finset.mem_filter.mp hvI).2 u huP huv.symm
      · exact (Finset.mem_filter.mp huI).2 v hvP huv
      · exact hIind u (Finset.mem_filter.mp huI).1 v (Finset.mem_filter.mp hvI).1 huv
    have hP_IP : P.card + IP.card ≤ 12 := by
      rw [← Finset.card_union_of_disjoint hIP_disj]; exact halpha12 _ hIP_ind
    have hIQ_disj : Disjoint Q IQ := by
      rw [Finset.disjoint_left]; intro v hvQ hvIQ
      exact (Finset.mem_sdiff.mp (hIZ (Finset.mem_filter.mp hvIQ).1)).2 (Finset.mem_union_right _ hvQ)
    have hIQ_antiQ : ∀ z ∈ IQ, ∀ q ∈ Q, ¬ G.Adj z q := by
      intro z hz q hq
      have hzI := (Finset.mem_filter.mp hz).1
      have hnex := (Finset.mem_filter.mp hz).2
      push Not at hnex
      exact hZQ_antiQ z (Finset.mem_filter.mpr ⟨hIZ hzI, hnex⟩) q hq
    have hIQ_ind : ∀ u ∈ Q ∪ IQ, ∀ v ∈ Q ∪ IQ, ¬ G.Adj u v := by
      intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huQ | huI <;> rcases Finset.mem_union.mp hv with hvQ | hvI
      · exact hc.indQ u huQ v hvQ huv
      · exact hIQ_antiQ v hvI u huQ huv.symm
      · exact hIQ_antiQ u huI v hvQ huv
      · exact hIind u (Finset.mem_filter.mp huI).1 v (Finset.mem_filter.mp hvI).1 huv
    have hQ_IQ : Q.card + IQ.card ≤ 12 := by
      rw [← Finset.card_union_of_disjoint hIQ_disj]; exact halpha12 _ hIQ_ind
    omega
  have hge11 : 11 ≤ Z.card := by
    by_contra hlt11
    have h910 : Z.card = 9 ∨ Z.card = 10 := by omega
    rcases h910 with h9 | h10
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
      have h1 := halphaZ {z} (Finset.singleton_subset_iff.mpr hz)
        (fun u hu v hv huv => by
          rw [Finset.mem_singleton] at hu hv; subst hu hv; exact G.loopless.irrefl _ huv)
      simp at h1; omega
    · apply hno9
      apply cycle9_of_card10_alpha_le_1 h10
      intro u hu v hv hne
      by_contra hnadj
      have h2 := halphaZ {u, v} (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact hu; rw [Finset.mem_singleton.mp hx']; exact hv)
        (fun a ha b hb hab => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact G.loopless.irrefl _ hab
          · exact hnadj hab
          · exact hnadj hab.symm
          · exact G.loopless.irrefl _ hab)
      rw [Finset.card_pair hne] at h2; omega
  exact ⟨hge11, by omega⟩
def orderedEdgesIn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

/-- Number of edges between disjoint vertex sets `S` and `T`. -/
def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

lemma crossEdges_eq_sum_deg {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, (T.filter (G.Adj u)).card := by
  unfold crossEdges
  have hbi : (S ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      S.biUnion (fun u => (T.filter (G.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
      have h1 : u' = x := (Prod.mk.inj heq).1
      have h2 : v' = y := (Prod.mk.inj heq).2
      subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

lemma two_mul_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : V, G.degree v = crossEdges G Finset.univ Finset.univ
  rw [crossEdges_eq_sum_deg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

lemma crossEdges_comm {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

lemma orderedEdgesIn_indep_eq_zero {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    orderedEdgesIn G S = 0 := by
  unfold orderedEdgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hp' := Finset.mem_product.mp hp
  exact hind p.1 hp'.1 p.2 hp'.2

lemma orderedEdgesIn_union_disjoint {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T) :
    orderedEdgesIn G (S ∪ T) = orderedEdgesIn G S + 2 * crossEdges G S T + orderedEdgesIn G T := by
  unfold orderedEdgesIn crossEdges
  have h1 : (S ∪ T) ×ˢ (S ∪ T) = (S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S) ∪ (T ×ˢ T) := by
    ext ⟨u, v⟩; simp only [Finset.mem_product, Finset.mem_union]; tauto
  have hf : ∀ A B : Finset (V × V), Disjoint A B →
      ((A ∪ B).filter (fun p => G.Adj p.1 p.2)).card =
      (A.filter (fun p => G.Adj p.1 p.2)).card + (B.filter (fun p => G.Adj p.1 p.2)).card := by
    intro A B hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hAB
  have hd_ss_st : Disjoint (S ×ˢ S) (S ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
  have hd_1_ts : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T)) (T ×ˢ S) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have huT := (Finset.mem_product.mp h2).1
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1a).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1b).1 huT
  have hd_2_tt : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S)) (T ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have huT := (Finset.mem_product.mp h2).1
    have hvT := (Finset.mem_product.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1c
    · rcases Finset.mem_union.mp h1a with h1aa | h1ab
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1aa).1 huT
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1ab).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1c).2 hvT
  rw [h1, hf _ _ hd_2_tt, hf _ _ hd_1_ts, hf _ _ hd_ss_st]
  have hsym : ((T ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card := crossEdges_comm G T S
  omega

lemma crossEdges_union_left {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S1 S2 T : Finset V} (hdisj : Disjoint S1 S2) :
    crossEdges G (S1 ∪ S2) T = crossEdges G S1 T + crossEdges G S2 T := by
  rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, Finset.sum_union hdisj]

lemma crossEdges_union_right {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T1 T2 : Finset V} (hdisj : Disjoint T1 T2) :
    crossEdges G S (T1 ∪ T2) = crossEdges G S T1 + crossEdges G S T2 := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm, crossEdges_comm G T2 S]

lemma crossEdges_le_card_mul_card {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T ≤ S.card * T.card := by
  unfold crossEdges
  calc ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card
      ≤ (S ×ˢ T).card := Finset.card_filter_le _ _
    _ = S.card * T.card := Finset.card_product S T

open Finset

abbrev V := Fin 33
abbrev VS := Finset V
abbrev Graph := SimpleGraph V
abbrev Ind {W : Type} (H : SimpleGraph W) (S : Finset W) :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

def edges {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) := orderedEdgesIn G S / 2
abbrev deg {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) (x : W) := (S.filter (G.Adj x)).card

section Counts
variable {W T : Type} [DecidableEq W] [DecidableEq T] (H : SimpleGraph W)
  [DecidableRel H.Adj]

lemma image_edges (f : T → W) (hf : Function.Injective f) (A : Finset T) :
    orderedEdgesIn H (A.image f) = orderedEdgesIn (H.comap f) A := by
  unfold orderedEdgesIn
  symm
  apply card_bij (fun p _ => (f p.1, f p.2))
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hp).1,
      mem_image_of_mem _ (mem_product.mp hp).2⟩, h⟩
  · intro p _ q _ h
    exact Prod.ext (hf (Prod.mk.inj h).1) (hf (Prod.mk.inj h).2)
  · rintro ⟨x,y⟩ h
    obtain ⟨h, ha⟩ := mem_filter.mp h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    exact ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb'⟩, ha⟩, rfl⟩

lemma image_val (A : Finset W) :
    (univ : Finset A).image Subtype.val = A := by ext; simp

lemma double (A : Finset W) : 2 * edges H A = orderedEdgesIn H A := by
  have h := image_edges H (@Subtype.val W (· ∈ A)) Subtype.val_injective univ
  rw [image_val, ← two_mul_edgeFinset_card] at h
  unfold edges
  omega

lemma on_image [Fintype T] (f : T → W) (hf : Function.Injective f) :
    edges H (univ.image f) = (H.comap f).edgeFinset.card := by
  rw [edges, image_edges H f hf, ← two_mul_edgeFinset_card]; omega

lemma on_all [Fintype W] : edges H univ = H.edgeFinset.card := by
  rw [edges, ← two_mul_edgeFinset_card]; omega

lemma split_edges {A B : Finset W} (hd : Disjoint A B) :
    edges H (A ∪ B) = edges H A + edges H B + crossEdges H A B := by
  have h := orderedEdgesIn_union_disjoint H hd
  rw [← double, ← double, ← double] at h
  omega

lemma split_sub {A B : Finset W} (h : A ⊆ B) :
    edges H B = edges H A + edges H (B \ A) + crossEdges H (B \ A) A := by
  rw [crossEdges_comm, ← split_edges H disjoint_sdiff, union_sdiff_of_subset h]

lemma no_edges {A : Finset W} (h : Ind H A) : edges H A = 0 := by
  rw [edges, orderedEdgesIn_indep_eq_zero H h]

lemma cut_bound {A B : Finset W} {k : ℕ} (h : ∀ x ∈ A, deg H B x ≤ k) :
    crossEdges H A B ≤ A.card * k := by
  rw [crossEdges_eq_sum_deg]
  simpa using (sum_le_sum h : ∑ x ∈ A, deg H B x ≤ ∑ _ ∈ A, k)

lemma erase_edges {A : Finset W} {x : W} (hx : x ∈ A) :
    edges H A = edges H (A.erase x) + deg H A x := by
  have h := split_edges H (disjoint_singleton_left.mpr (notMem_erase x A))
  have h0 : edges H {x} = 0 := no_edges H (by simp [Ind])
  have he : (A.erase x).filter (H.Adj x) = A.filter (H.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.2,h.2⟩,
      fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rw [singleton_union, insert_erase hx,h0,zero_add,crossEdges_eq_sum_deg,sum_singleton,he] at h
  exact h

lemma deg_image (f : T → W) (hf : Function.Injective f) (A : Finset T) (x : W) :
    deg H (A.image f) x = (A.filter (fun i => H.Adj x (f i))).card := by
  rw [deg,filter_image,card_image_of_injective _ hf]

lemma deg_le (S : Finset W) (x : W) : deg H S x ≤ S.card := card_filter_le _ _

lemma deg_mono {A B : Finset W} (h : A ⊆ B) (x : W) :
    deg H A x ≤ deg H B x := card_le_card (filter_subset_filter _ h)

lemma deg_union {A B : Finset W} (hd : Disjoint A B) (x : W) :
    deg H (A ∪ B) x = deg H A x + deg H B x := by
  rw [deg,filter_union,card_union_of_disjoint (disjoint_filter_filter hd)]

lemma deg_add {A B : Finset W} (h : A ⊆ B) (x : W) :
    deg H B x ≤ deg H A x + (B.card - A.card) := by
  have a := deg_union H (disjoint_sdiff : Disjoint A (B \ A)) x
  rw [union_sdiff_of_subset h] at a
  rw [a, ← card_sdiff_of_subset h]
  exact Nat.add_le_add_left (deg_le H _ _) _

lemma complete_bound (A : Finset W) : 2 * edges H A ≤ A.card * (A.card - 1) := by
  rw [double]
  apply cut_bound H
  intro x hx
  rw [← card_erase_of_mem hx]
  exact card_le_card fun y hy => mem_erase.mpr
    ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩

end Counts

def IsSimplePath {W : Type} (H : SimpleGraph W) (L : List W) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj
def IsConnectedG {W : Type} (H : SimpleGraph W) : Prop :=
  ∀ u v : W, ∃ L : List W, IsSimplePath H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

/-- A graph `H` is 2-connected (`|W| ≥ 3`, connected, and deleting any single vertex leaves it connected). -/
def IsTwoConnected {W : Type} (H : SimpleGraph W) : Prop :=
  IsConnectedG H ∧
  ∀ x u v : W, u ≠ x → v ≠ x →
    ∃ L : List W, IsSimplePath H L ∧ x ∉ L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v


structure EGHyp : Prop where
  erdos_gallai_c9 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], (∀ k, 9 ≤ k → ¬ cycleGraph k ⊑ H) →
      H.edgeFinset.card ≤ 4 * (Fintype.card W - 1)
  dirac_2conn_cycle_ge_9 : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], 9 ≤ Fintype.card W → IsTwoConnected H →
      (∀ v, 5 ≤ H.degree v) → ∃ k, 9 ≤ k ∧ cycleGraph k ⊑ H

def step {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def verts {n : ℕ} (f : Fin n → V) := univ.image f
structure Cyc (G : Graph) (S : VS) {n : ℕ} (f : Fin n → V) : Prop where
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  adj : ∀ i, G.Adj (f i) (f (step i))

def HasC (G : Graph) (S : VS) (n : ℕ) := ∃ f : Fin n → V, Cyc G S f
def Short (G : Graph) (S : VS) := ∀ n, 9 ≤ n → ¬ HasC G S n

variable {G : Graph} [DecidableRel G.Adj] {S T : VS} {n k : ℕ} {f : Fin n → V}
  {x y u v : V}

lemma vm (f : Fin n → V) (i : Fin n) : f i ∈ verts f := mem_image_of_mem _ (mem_univ _)

lemma vc (hf : Function.Injective f) : (verts f).card = n := by
  simp [verts, card_image_of_injective _ hf]

lemma Cyc.sub (c : Cyc G S f) : verts f ⊆ S := image_subset_iff.mpr fun i _ => c.mem i

lemma Cyc.le (c : Cyc G S f) : n ≤ S.card := vc c.inj ▸ card_le_card c.sub

lemma Cyc.mono (c : Cyc G S f) (h : S ⊆ T) : Cyc G T f :=
  ⟨c.inj,fun i => h (c.mem i),c.adj⟩

lemma Short.sub (a : Short G S) (h : T ⊆ S) : Short G T :=
  fun n hn ⟨_,c⟩ => a n hn ⟨_,c.mono h⟩

lemma Cyc.ten {f : Fin 10 → V} (c : Cyc G S f) (i : Fin 10) :
    G.Adj (f i) (f (i+1)) := c.adj i

lemma noNine (h : ¬ cycleGraph 9 ⊑ G) (S : VS) : ¬ HasC G S 9 :=
  fun ⟨f,c⟩ => h (mkCopyCycle9 f c.inj c.adj)

lemma liftCopy {W : Type} (g : W → V) (hi : Function.Injective g)
    (hm : ∀ i, g i ∈ S) (hn : 2 ≤ n) (h : cycleGraph n ⊑ G.comap g) : HasC G S n := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  obtain ⟨a⟩ := h
  refine ⟨g ∘ a.toHom, hi.comp a.injective, fun i => hm _, fun i => a.toHom.map_adj ?_⟩
  rw [cycleGraph_adj]
  right
  have he : step i = i + 1 := by
    apply Fin.ext
    change _ = (i.val + (1 : Fin (m+2)).val) % _
    rw [show (1 : Fin (m+2)).val = 1 from Nat.mod_eq_of_lt (show (1:ℕ) < m+2 by omega)]; rfl
  rw [he,add_sub_cancel_left]

lemma short_bound (eg : EGHyp) (a : Short G S) :
    edges G S ≤ 4 * (S.card - 1) := by
  have h := eg.erdos_gallai_c9 S (G.comap Subtype.val) fun k hk h =>
    a _ hk (liftCopy _ Subtype.val_injective (fun i => i.prop) (by omega) h)
  rw [Fintype.card_coe, ← on_image G _ Subtype.val_injective, image_val] at h
  exact h

lemma closePath (p : HasSimplePathIn G S k x y) (e : G.Adj y x) :
    HasC G S (k+1) := by
  obtain ⟨g,hi,hm,rfl,rfl,ha⟩ := p
  refine ⟨g,hi,hm,fun i => ?_⟩
  by_cases h : i.val < k
  · have hs : step i = ⟨i.val+1,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hs]; exact ha ⟨i,h⟩
  have hs : step i = 0 := Fin.ext (by simp [step,show i.val = k by omega])
  rw [hs, show i = ⟨k, by omega⟩ from Fin.ext (show i.val = k by omega)]
  exact e

lemma external (p : HasSimplePathIn G T k u v) (sub : T ⊆ S)
    (hx : x ∈ S) (ho : x ∉ T) (a : G.Adj x u) (b : G.Adj x v) :
    HasC G S (k+2) := closePath (hasSimplePathIn_mono (insert_subset hx sub)
      (hasSimplePathIn_cons ho a p)) b.symm

lemma path_map {W : Type} {H : SimpleGraph W} {A : Finset W} {a b : W}
    (g : W → V) (hi : Function.Injective g) (hm : ∀ i ∈ A, g i ∈ S)
    (ha : ∀ i j, H.Adj i j → G.Adj (g i) (g j)) (p : HasSimplePathIn H A k a b) :
    HasSimplePathIn G S k (g a) (g b) := by
  obtain ⟨q,hq,hmem,rfl,rfl,hadj⟩ := p
  exact ⟨g ∘ q, hi.comp hq, fun i => hm _ (hmem i),rfl,rfl,fun i => ha _ _ (hadj i)⟩

lemma arc (c : Cyc G S f) (i j : Fin n) (hk : k < n)
    (h : (i.val + k) % n = j.val) : HasSimplePathIn G (verts f) k (f i) (f j) := by
  let t : Fin (k+1) → Fin n := fun a => ⟨(i.val + a.val) % n, Nat.mod_lt _ (by omega)⟩
  have hi : Function.Injective t := by
    intro a b he
    have e := congrArg Fin.val he
    dsimp [t] at e
    have aux (z : Fin (k+1)) : (i.val + z.val) % n =
        if i.val + z.val < n then i.val + z.val else i.val + z.val - n := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [aux, aux] at e
    split_ifs at e <;> exact Fin.ext (by omega)
  refine ⟨f ∘ t,c.inj.comp hi,fun a => vm f _,congrArg f (Fin.ext (by simp [t,Nat.mod_eq_of_lt i.isLt])),
    congrArg f (Fin.ext h),fun a => ?_⟩
  have he : t ⟨a.val+1,by omega⟩ = step (t ⟨a.val,by omega⟩) := by
    apply Fin.ext
    dsimp [t,step]
    rw [← Nat.add_assoc,Nat.mod_add_mod]
  simp only [Function.comp_apply,he]
  exact c.adj _


/-! ## The endpoint argument, used for both closure and the six-vertex path bound -/

lemma endpoint_cycle (p : HasSimplePathIn G S k x y) (sz : S.card = k+1)
    (d : k < deg G S x + deg G S y) : HasC G S (k+1) := by
  obtain ⟨q,qi,qm,rfl,rfl,qa⟩ := p
  have he : verts q = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => qm i) (by rw [vc qi,sz])
  let A := univ.filter fun i : Fin k => G.Adj (q 0) (q i.succ)
  let B := univ.filter fun i : Fin k => G.Adj (q (Fin.last k)) (q i.castSucc)
  have kp : 0 < k := by
    by_contra! hh
    have h0 : k = 0 := by omega
    subst k
    have se : S = {q 0} := by rw [← he]; simp [verts,Finset.univ_unique]
    simp [se,deg,filter_singleton] at d
  have hA : deg G S (q 0) ≤ A.card := by
    rw [← he,verts,deg_image G _ qi]
    apply card_le_card_of_injOn (fun i => (⟨i.val-1,by omega⟩ : Fin k))
    · intro i hi
      have ha := (mem_filter.mp hi).2
      have hi0 : i ≠ 0 := fun e => ha.ne (congrArg q e.symm)
      exact mem_filter.mpr ⟨mem_univ _,by
        have z : (0 : Fin (k+1)).val = 0 := rfl
        have ei : (⟨i.val-1,by omega⟩ : Fin k).succ = i := Fin.ext (by simp; omega)
        rw [ei]; exact ha⟩
    · intro i hi j hj e
      have h1 : i ≠ 0 := fun h => (mem_filter.mp hi).2.ne (congrArg q h.symm)
      have h2 : j ≠ 0 := fun h => (mem_filter.mp hj).2.ne (congrArg q h.symm)
      have := congrArg Fin.val e
      change i.val - 1 = j.val - 1 at this
      have z : (0 : Fin (k+1)).val = 0 := rfl
      exact Fin.ext (by omega)
  have hB : deg G S (q (Fin.last k)) ≤ B.card := by
    rw [← he,verts,deg_image G _ qi]
    apply card_le_card_of_injOn (fun i => (⟨i.val % k,Nat.mod_lt _ kp⟩ : Fin k))
    · intro i hi
      have ha := (mem_filter.mp hi).2
      have lt : i.val < k := by
        by_contra! hh
        exact ha.ne (congrArg q (Fin.ext (by simp; omega)))
      exact mem_filter.mpr ⟨mem_univ _,by
        simp only [Nat.mod_eq_of_lt lt]; exact ha⟩
    · intro i hi j hj e
      have lt (a : Fin (k+1)) (h : G.Adj (q (Fin.last k)) (q a)) : a.val < k := by
        by_contra! hh
        exact h.ne (congrArg q (Fin.ext (by simp;omega)))
      have := congrArg Fin.val e
      apply Fin.ext
      simpa only [Nat.mod_eq_of_lt (lt i (mem_filter.mp hi).2),
        Nat.mod_eq_of_lt (lt j (mem_filter.mp hj).2)] using this
  have hAB : ¬ Disjoint A B := by
    intro hd
    have l := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint hd,Fintype.card_fin] at l
    change k < deg G S (q 0) + deg G S (q (Fin.last k)) at d
    omega
  obtain ⟨i,h1,h2⟩ := not_disjoint_iff.mp hAB
  let t : Fin (k+1) → Fin (k+1) := fun a =>
    if _h : a.val ≤ i.val then a else ⟨k + i.val + 1 - a.val, by omega⟩
  have ti : Function.Injective t := by
    intro a b e
    have := congrArg Fin.val e
    dsimp [t] at this
    split_ifs at this <;> try simp only at this
    all_goals apply Fin.ext; omega
  refine ⟨q ∘ t,qi.comp ti,fun a => qm _,fun a => ?_⟩
  have hs : (step a).val = if a.val < k then a.val+1 else 0 := by
    simp only [step]; split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show a.val = k by omega,Nat.mod_self]
  simp only [Function.comp_apply]
  by_cases h : a.val = k
  · rw [if_neg (show ¬ a.val < k by omega)] at hs
    rw [show t a = i.succ by apply Fin.ext; dsimp [t]; split <;> (try simp) <;> omega,
        show t (step a) = 0 by apply Fin.ext; simp [t,hs]]
    exact (mem_filter.mp h1).2.symm
  rw [if_pos (show a.val < k by omega)] at hs
  rcases lt_trichotomy a.val i.val with l|l|l
  · rw [show t a = a by simp [t,l.le],show t (step a) = step a by
          simp [t,show (step a).val ≤ i.val by omega]]
    have e : step a = ⟨a.val+1,by omega⟩ := Fin.ext (by simp;omega)
    rw [e]; exact qa ⟨a.val,by omega⟩
  · rw [show t a = i.castSucc by simp [t,l]; exact Fin.ext l,
        show t (step a) = Fin.last k by apply Fin.ext; dsimp [t]; split <;> (try simp) <;> omega]
    exact (mem_filter.mp h2).2.symm
  · have e : (t (step a)).val + 1 = (t a).val := by
      dsimp [t]; split_ifs <;> (try simp only) <;> omega
    have e' : t a = ⟨(t (step a)).val + 1,by omega⟩ := Fin.ext e.symm
    rw [e']; exact (qa ⟨(t (step a)).val,by omega⟩).symm


lemma rotate9 {g : Fin 9 → V} (c : Cyc G S g) (a : Fin 9) :
    Cyc G S (fun i => g (a+i)) :=
  ⟨fun _ _ h => add_left_cancel (c.inj h),fun _ => c.mem _,fun i => by
    change G.Adj _ (g (a+(i+1)))
    rw [← add_assoc]; exact c.adj _⟩

lemma closure9 (sz : S.card = 9) (hn : ¬ HasC G S 9) (_hne : x ≠ y)
    (d : 9 ≤ deg G S x + deg G S y) :
    ¬ HasC (G ⊔ edge x y) S 9 := by
  rintro ⟨f,c⟩
  by_cases all : ∀ i, G.Adj (f i) (f (step i))
  · exact hn ⟨f,c.inj,c.mem,all⟩
  push Not at all
  obtain ⟨i,hi⟩ := all
  let g := fun j : Fin 9 => f (step i + j)
  have r : Cyc (G ⊔ edge x y) S g := rotate9 c (step i)
  have a : (edge x y).Adj (g 8) (g 0) := by
    have h : ∀ i : Fin 9, step i + 8 = i ∧ step i + 0 = step i := by decide
    dsimp [g]; rw [(h i).1,(h i).2]
    exact (c.adj i).resolve_left hi
  rw [edge_adj] at a
  have hpath : HasSimplePathIn G S 8 (g 0) (g 8) := by
    refine ⟨g,r.inj,r.mem,rfl,rfl,fun j => ?_⟩
    have hr : (G ⊔ edge x y).Adj (g j.castSucc) (g j.succ) := by
      rw [show j.succ = step j.castSucc from (by decide : ∀ l : Fin 8,
        l.succ = step l.castSucc) j]; exact r.adj _
    apply Or.resolve_right hr
    rw [edge_adj]
    have m : g j.castSucc ≠ g 8 := r.inj.ne ((by decide : ∀ i : Fin 8, i.castSucc ≠ 8) j)
    have l : g j.succ ≠ g 8 ∨ g j.castSucc ≠ g 0 := by
      rcases (by decide : ∀ j : Fin 8, j.succ ≠ 8 ∨ j.castSucc ≠ 0) j with e|e
      · exact .inl (r.inj.ne e)
      · exact .inr (r.inj.ne e)
    grind
  apply hn (endpoint_cycle hpath sz _)
  rcases a with ⟨e,b⟩|⟨e,b⟩ <;> rw [e,b] <;> omega

lemma maximize {α : Type} [Finite α] (P : α → Prop) (m : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → m b ≤ m a := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,hm⟩ := (univ.filter P).exists_max_image m ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c hc => hm c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

lemma more_edges {H : Graph} [DecidableRel H.Adj] (h : G ≤ H)
    (hx : x ∈ S) (hy : y ∈ S) (na : ¬ G.Adj x y) (a : H.Adj x y) :
    orderedEdgesIn G S < orderedEdgesIn H S := by
  apply card_lt_card
  refine ⟨fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,h (mem_filter.mp hp).2⟩, ?_⟩
  intro he
  have m := @he (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,a⟩)
  exact na (mem_filter.mp m).2

lemma saturate (sz : S.card = 9) (hn : ¬ HasC G S 9) :
    ∃ H : Graph, ∃ _ : DecidableRel H.Adj, G ≤ H ∧ ¬ HasC H S 9 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ H.Adj x y → deg H S x + deg H S y ≤ 8 := by
  classical
  let F := fun H : Graph => G ≤ H ∧ ¬ HasC H S 9
  let score (H : Graph) := orderedEdgesIn H S
  obtain ⟨H,⟨hge,hno⟩,hmax⟩ := maximize F score ⟨G,le_rfl,hn⟩
  refine ⟨H,inferInstance,hge,hno,fun x hx y hy ne na => ?_⟩
  by_contra! h
  have hh := hmax (H ⊔ edge x y) ⟨hge.trans le_sup_left,
    closure9 sz hno ne h⟩
  apply (not_lt_of_ge hh)
  exact @more_edges H _ S x y (H ⊔ edge x y) (fun _ _ => Classical.propDecidable _)
    le_sup_left hx hy na (.inr (by simp [edge_adj,ne]))

lemma drop_set (h : T ⊆ S) {d : ℕ} (hd : ∀ x ∈ T, deg G S x ≤ d) :
    edges G S ≤ edges G (S \ T) + T.card * d := by
  have cut := cut_bound G hd
  have p := split_sub G h
  have e : crossEdges G T S = orderedEdgesIn G T + crossEdges G T (S \ T) := by
    have a := crossEdges_union_right G (S := T) (disjoint_sdiff : Disjoint T (S \ T))
    rw [union_sdiff_of_subset h] at a
    exact a
  rw [e,← double,crossEdges_comm] at cut
  omega

lemma mono_deg {H : Graph} [DecidableRel H.Adj] (h : G ≤ H) (S : VS) (x : V) :
    deg G S x ≤ deg H S x := card_le_card fun _ ha =>
  mem_filter.mpr ⟨(mem_filter.mp ha).1,h (mem_filter.mp ha).2⟩

lemma enumerate (sz : S.card = n) : ∃ f : Fin n → V,
    Function.Injective f ∧ ∀ i, f i ∈ S :=
  ⟨fun i => ((equivFinOfCardEq sz).symm i).val,
   Subtype.val_injective.comp (equivFinOfCardEq sz).symm.injective,fun _ => Subtype.prop _⟩

theorem order9_min_two (sz : S.card = 9) (hn : ¬ HasC G S 9)
    (hd : ∀ x ∈ S, 2 ≤ deg G S x) : edges G S ≤ 26 := by
  obtain ⟨H,dec,hge,hno,cl⟩ := saturate sz hn
  let M := (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  have hm : M.Nonempty := by
    obtain ⟨f,fi,fm⟩ := enumerate sz
    by_contra hem
    apply hno
    refine ⟨f,fi,fm,fun i => ?_⟩
    by_contra na
    exact hem ⟨(f i,f (step i)),mem_filter.mpr ⟨mem_product.mpr ⟨fm i,fm (step i)⟩,
      fi.ne ((by decide : ∀ i : Fin 9, i ≠ step i) i),na⟩⟩
  obtain ⟨⟨u,v⟩,h,hmax⟩ := M.exists_max_image (fun p => deg H S p.1 + deg H S p.2) hm
  obtain ⟨hp,ne,na⟩ := mem_filter.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  have l := cl u hu v hv ne na
  have aux (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hl : deg H S x ≤ deg H S y)
      (e : deg H S x + deg H S y = deg H S u + deg H S v) : edges G S ≤ 26 := by
    let i := deg H S x
    have il : 2 ≤ i := (hd _ hx).trans (mono_deg hge _ _)
    have iu : i ≤ 4 := by unfold i; omega
    let A := S.erase y \ S.filter (H.Adj y)
    have sub : S.filter (H.Adj y) ⊆ S.erase y := fun _ a =>
      mem_erase.mpr ⟨(mem_filter.mp a).2.ne.symm,(mem_filter.mp a).1⟩
    have ia : i ≤ A.card := by
      unfold A
      rw [card_sdiff_of_subset sub,card_erase_of_mem hy,sz]
      change i ≤ 9 - 1 - deg H S y
      unfold i; omega
    obtain ⟨T,ht,ct⟩ := le_card_iff_exists_subset_card.mp ia
    have sub' : T ⊆ S := fun _ h => mem_of_mem_erase (mem_sdiff.mp (ht h)).1
    have b : edges G S ≤ edges G (S \ T) + T.card * i := by
      apply drop_set sub'
      intro z hz
      have hz' := mem_sdiff.mp (ht hz)
      have hzy : ¬ H.Adj z y := fun a => hz'.2 (mem_filter.mpr ⟨sub' hz,a.symm⟩)
      have ma : deg H S z + deg H S y ≤ deg H S u + deg H S v :=
        hmax (z,y) (mem_filter.mpr ⟨mem_product.mpr ⟨sub' hz,hy⟩,(mem_erase.mp hz'.1).1,hzy⟩)
      exact (mono_deg hge S z).trans (by unfold i; omega)
    have cb := complete_bound G (S \ T)
    rw [card_sdiff_of_subset sub',sz,ct] at cb
    rw [ct] at b
    interval_cases i <;> norm_num at b cb <;> omega
  rcases le_total (deg H S u) (deg H S v) with a|a
  · exact aux u v hu hv a rfl
  · exact aux v u hv hu a (add_comm _ _)


def HC8 (G : Graph) (S : VS) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → HasSimplePathIn G S 7 x y

lemma clique_path (sz : S.card = 8)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : HC8 G S := by
  intro x hx y hy ne
  let e := (equivFinOfCardEq sz).symm
  let a := e.symm ⟨x,hx⟩
  let b := e.symm ⟨y,hy⟩
  let t := Equiv.swap 0 a
  let r := Equiv.swap 7 (t b)
  have tb : t b ≠ 0 := by
    intro he
    have ba : b = a := t.injective (by rw [he]; simp [t])
    exact ne (congrArg Subtype.val (e.symm.injective ba.symm))
  let q := fun i => (e (t (r i))).val
  have inj : Function.Injective q :=
    Subtype.val_injective.comp (e.injective.comp (t.injective.comp r.injective))
  refine ⟨q,inj,fun _ => Subtype.prop _,?_,?_,fun i => hc _ (Subtype.prop _) _
    (Subtype.prop _) (inj.ne (by apply Fin.ne_of_val_ne; simp))⟩
  · simp [q,r,Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 8) ≠ 7) tb.symm,t,a]
  · change (e (t (r 7))).val = y
    simp [r,t,b]

theorem ore_eight (sz : S.card = 8) (e : 24 ≤ edges G S) : HC8 G S := by
  intro x hx y hy ne
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ \ S).card by
    rw [card_sdiff_of_subset (subset_univ _),sz]; decide)
  have zo := (mem_sdiff.mp hz).2
  let T := insert z S
  have sz' : T.card = 9 := by rw [show T = insert z S from rfl,card_insert_of_notMem zo,sz]
  have st : S ⊆ T := subset_insert _ _
  let K : Graph := {
    Adj := fun a b => (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨
      (a = z ∧ (b = x ∨ b = y)) ∨ (b = z ∧ (a = x ∨ a = y))
    symm := by constructor; rintro a b (⟨ha,hb,h⟩|h|h)
               · exact .inl ⟨hb,ha,h.symm⟩
               · exact .inr (.inr h)
               · exact .inr (.inl h)
    loopless := ⟨by intro a; simp; grind⟩ }
  have cyc : HasC K T 9 := by
    by_contra hn
    obtain ⟨H,dec,hge,hno,cl⟩ := saturate sz' hn
    have clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → H.Adj a b := by
      intro a ha b hb hab
      by_contra nab
      have l := cl a (st ha) b (st hb) hab nab
      have m (u : V) (hu : u ∈ S) : deg G S u ≤ deg H T u :=
        card_le_card fun _ ht => mem_filter.mpr ⟨st (mem_filter.mp ht).1,
          hge (.inl ⟨hu,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)⟩
      have hb' := mem_erase.mpr ⟨hab.symm,hb⟩
      have a1 := erase_edges G ha
      have b1 := erase_edges G hb'
      have c1 := complete_bound G ((S.erase a).erase b)
      rw [card_erase_of_mem hb',card_erase_of_mem ha,sz] at c1
      have := deg_mono G (erase_subset a S) b
      have := m a ha
      have := m b hb
      omega
    exact hno (external (clique_path sz clique x hx y hy ne) st (mem_insert_self _ _) zo
      (hge (.inr (.inl ⟨rfl,.inl rfl⟩))) (hge (.inr (.inl ⟨rfl,.inr rfl⟩))))
  obtain ⟨g,c⟩ := cyc
  have he : verts g = T := eq_of_subset_of_card_le c.sub (by rw [vc c.inj,sz'])
  obtain ⟨a,_,ha⟩ := mem_image.mp (show z ∈ verts g by rw [he]; exact mem_insert_self _ _)
  let q := fun i : Fin 9 => g (a+i)
  have r : Cyc K T q := rotate9 c a
  have q0 : q 0 = z := by simp [q,ha]
  have qm (i : Fin 8) : q i.succ ∈ S :=
    (mem_insert.mp (r.mem i.succ)).resolve_left (by rw [← q0]; exact r.inj.ne (by simp))
  have p : HasSimplePathIn G S 7 (q 1) (q 8) := by
    refine ⟨fun i => q i.succ,r.inj.comp (Fin.succ_injective _),qm,rfl,rfl,fun i => ?_⟩
    have h := r.adj i.castSucc.succ
    rw [show step i.castSucc.succ = i.succ.succ from
      (by decide : ∀ i : Fin 7, step i.castSucc.succ = i.succ.succ) i] at h
    rcases h with h|h|h
    · exact h.2.2
    · exact (zo (h.1 ▸ qm i.castSucc)).elim
    · exact (zo (h.1 ▸ qm i.succ)).elim
  have a1 : K.Adj z (q 1) := q0 ▸ (show K.Adj (q 0) (q 1) from r.adj 0)
  have a8 : K.Adj z (q 8) := q0 ▸ (show K.Adj (q 0) (q 8) from (r.adj 8).symm)
  have ends (b : V) (h : K.Adj z b) : b = x ∨ b = y := by
    rcases h with h|h|h
    · exact (zo h.1).elim
    · exact h.2
    · exact (h.2.elim (fun h => (zo (h.symm ▸ hx)).elim) (fun h => (zo (h.symm ▸ hy)).elim))
  have neq : q 1 ≠ q 8 := r.inj.ne (by decide)
  rcases ends _ a1 with h|h <;> rcases ends _ a8 with k|k <;>
    rw [h,k] at p neq
  · exact (neq rfl).elim
  · exact p
  · exact hasSimplePathIn_symm p
  · exact (neq rfl).elim


lemma reach_cut {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (sz : 3 ≤ Fintype.card W)
    (h : ¬ IsTwoConnected H) :
    ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
      ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
  classical
  have aux (P : W → Prop) (u v z : W) (hu : P u) (uz : u ≠ z) (hz : ∀ w, w ≠ z → P w)
      (hv : v ≠ z) (hn : ¬ ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u) :
      ∃ (T : Finset W) (z u v : W), u ∈ T ∧ u ≠ z ∧ v ∉ T ∧ v ≠ z ∧
        ∀ a ∈ T, ∀ b, H.Adj a b → b ∈ T ∨ b = z := by
    let T := univ.filter fun w => ∃ L : List W, IsSimplePath H L ∧ (∀ x ∈ L, P x) ∧
        ∃ e : L ≠ [], L.head e = w ∧ L.getLast e = u
    refine ⟨T,z,u,v,mem_filter.mpr ⟨mem_univ _,[u],by simp [IsSimplePath,hu]⟩,uz,
      fun h => hn (mem_filter.mp h).2,hv,fun a ha b ab => ?_⟩
    by_cases bz : b = z
    · exact .inr bz
    left
    obtain ⟨L,⟨nd,ad⟩,pm,e,ah,ul⟩ := (mem_filter.mp ha).2
    have tail (l : List W) (ne : l ≠ []) (sub : l <:+ L) (hd : l.head ne = b) : b ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,l,⟨nd.sublist sub.sublist,?_
        ⟩,fun x hx => pm x (sub.subset hx),ne,hd,?_⟩
      · exact ad.suffix sub
      · obtain ⟨w,rfl⟩ := sub
        simpa [List.getLast_append, ne] using ul
    by_cases bl : b ∈ L
    · obtain ⟨l,r,eq⟩ := List.append_of_mem bl
      exact tail (b::r) (by simp) ⟨l,eq.symm⟩ rfl
    refine mem_filter.mpr ⟨mem_univ _,b::L,⟨List.nodup_cons.mpr ⟨bl,nd⟩,?_⟩,?_,
      by simp,rfl,?_⟩
    · cases L with
      | nil => contradiction
      | cons x xs =>
        change x = a at ah
        exact List.isChain_cons_cons.mpr ⟨ah.symm ▸ ab.symm,ad⟩
    · simpa [hz _ bz] using pm
    · simpa [List.getLast_cons e] using ul
  by_cases hc : IsConnectedG H
  · have he : ∃ z v u, v ≠ z ∧ u ≠ z ∧ ¬ ∃ L : List W, IsSimplePath H L ∧ z ∉ L ∧
        ∃ e : L ≠ [], L.head e = v ∧ L.getLast e = u := by
      by_contra! hh; exact h ⟨hc,hh⟩
    obtain ⟨z,v,u,hv,hu,hn⟩ := he
    apply aux (· ≠ z) u v z hu hu (fun _ h => h) hv
    rintro ⟨l,p,m,a⟩; exact hn ⟨l,p,fun hz => m _ hz rfl,a⟩
  · unfold IsConnectedG at hc
    obtain ⟨v,hv⟩ := not_forall.mp hc
    obtain ⟨u,hu⟩ := not_forall.mp hv
    have vu : v ≠ u := by
      rintro rfl; exact hu ⟨[v],by simp [IsSimplePath]⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ \ ({v,u} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair vu]; omega)
    simp at hz
    apply aux (fun _ => True) u v z trivial (Ne.symm hz.2) (fun _ _ => trivial) (Ne.symm hz.1)
    rintro ⟨l,p,_,a⟩; exact hu ⟨l,p,a⟩

lemma cut_zero (a : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : crossEdges G S T = 0 := by
  apply card_eq_zero.mpr
  rw [filter_eq_empty_iff]
  intro p hp
  exact a _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

lemma cut_split (eg : EGHyp) (hn : 9 ≤ S.card) (h : Short G S)
    (d : ∀ v ∈ S, 5 ≤ deg G S v) :
    ∃ A ⊆ S, ∃ B ⊆ S, 6 ≤ A.card ∧ 6 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card ≤ S.card + 1 ∧ edges G S ≤ edges G A + edges G B := by
  let H : SimpleGraph S := G.comap Subtype.val
  have nc : ¬ IsTwoConnected H := by
    intro hc
    have dh (x : S) : 5 ≤ H.degree x := by
      rw [← H.card_neighborFinset_eq_degree]
      have e : H.neighborFinset x = univ.filter (fun i : S => G.Adj x.val i.val) := by
        ext; simp [H]
      rw [e,← deg_image G _ Subtype.val_injective, image_val]
      exact d _ x.prop
    obtain ⟨k,hk,c⟩ := eg.dirac_2conn_cycle_ge_9 H (by simpa) hc dh
    exact h k hk (liftCopy _ Subtype.val_injective (fun i => i.prop) (by omega) c)
  obtain ⟨R,z,u,v,hu,uz,hv,vz,sep⟩ := reach_cut H (by rw [Fintype.card_coe]; omega) nc
  let T := (R.erase z).image Subtype.val
  let A := insert z.val T
  let B := S \ T
  have ts : T ⊆ S := image_subset_iff.mpr fun i _ => i.prop
  have za : z.val ∈ S := z.prop
  have zt : z.val ∉ T := by simp [T]
  have zb : z.val ∈ B := mem_sdiff.mpr ⟨za,zt⟩
  have eq : A = insert z.val T := rfl
  have sa : A ⊆ S := eq.symm ▸ insert_subset za ts
  have sb : B ⊆ S := sdiff_subset
  have va : v.val ∉ A := by simp [A,T,Subtype.val_injective.eq_iff,vz,hv]
  have no (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ B.erase z.val) : ¬ G.Adj a b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    let j : S := ⟨b,sb (mem_of_mem_erase hb)⟩
    have jz : j ≠ z := fun e => (mem_erase.mp hb).1 (congrArg Subtype.val e)
    intro ab
    have hj := (sep i (mem_of_mem_erase hi) j ab).resolve_right jz
    exact (mem_sdiff.mp (mem_of_mem_erase hb)).2
      (mem_image_of_mem Subtype.val (mem_erase.mpr ⟨jz,hj⟩))
  have high (a : V) (ha : a ∈ S) (X : VS) (ax : a ∈ X)
      (hh : ∀ b ∈ S, G.Adj a b → b ∈ X) : 6 ≤ X.card := by
    have ht : S.filter (G.Adj a) ⊆ X.erase a := fun _ hb =>
      mem_erase.mpr ⟨(mem_filter.mp hb).2.ne.symm,hh _ (mem_filter.mp hb).1 (mem_filter.mp hb).2⟩
    have l := (d a ha).trans (card_le_card ht)
    rw [card_erase_of_mem ax] at l
    omega
  have va' : v.val ∈ B.erase z.val := mem_erase.mpr ⟨fun e => vz (Subtype.ext e),
    mem_sdiff.mpr ⟨v.prop,fun ht => va (eq.symm ▸ mem_insert_of_mem ht)⟩⟩
  have hb := high v.val v.prop B (mem_of_mem_erase va') (by
    intro b hb ha
    exact mem_sdiff.mpr ⟨hb,fun ht => no _ ht _ va' ha.symm⟩)
  have ut : u.val ∈ T := mem_image_of_mem _ (mem_erase.mpr ⟨uz,hu⟩)
  have ha := high u.val u.prop A (mem_insert_of_mem ut) (by
    intro b hb he
    rw [eq,mem_insert]
    by_contra! hh
    exact no _ ut _ (mem_erase.mpr ⟨hh.1,mem_sdiff.mpr ⟨hb,hh.2⟩⟩) he)
  have sz : A.card = T.card + 1 := by rw [eq,card_insert_of_notMem zt]
  have sb' : B.card + T.card = S.card := card_sdiff_add_card_eq_card ts
  refine ⟨A,sa,B,sb,ha,hb,by omega,by omega,by omega,?_⟩
  have p := split_sub G ts
  change edges G S = edges G T + edges G B + crossEdges G B T at p
  have a := erase_edges G (mem_insert_self z.val T)
  rw [erase_insert zt,show deg G (insert z.val T) z.val = deg G T z.val by simp [deg,filter_insert]] at a
  have l : crossEdges G B T = deg G T z.val := by
    rw [crossEdges_eq_sum_deg,sum_eq_single_of_mem _ zb]
    intro b hb ne
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e =>
      no w hw b (mem_erase.mpr ⟨ne,hb⟩) e.symm)
  rw [eq]; omega


def Bip (G : Graph) (S : VS) := ∃ A B : VS, Disjoint A B ∧ A ∪ B = S ∧ Ind G A ∧ Ind G B

lemma Bip.sub (b : Bip G S) (s : T ⊆ S) : Bip G T := by
  obtain ⟨A,B,d,rfl,a,b⟩ := b
  exact ⟨A ∩ T,B ∩ T,d.mono (inter_subset_left) (inter_subset_left),
    by ext; simp only [mem_union,mem_inter]; grind,
    fun _ h _ k => a _ (mem_inter.mp h).1 _ (mem_inter.mp k).1,
    fun _ h _ k => b _ (mem_inter.mp h).1 _ (mem_inter.mp k).1⟩

lemma Bip.bound (b : Bip G S) : 4 * edges G S ≤ S.card * S.card := by
  obtain ⟨A,B,d,rfl,a,b⟩ := b
  rw [split_edges G d,no_edges G a,no_edges G b,card_union_of_disjoint d]
  nlinarith [crossEdges_le_card_mul_card G A B, sq_nonneg ((A.card:ℤ) - B.card)]

def NoHC (G : Graph) (S : VS) := ∀ T ⊆ S, T.card = 8 → ¬ HC8 G T

theorem order9_bounds (sz : S.card = 9) (hn : ¬ HasC G S 9) :
    edges G S ≤ 29 ∧ (NoHC G S → edges G S ≤ 27) := by
  by_cases hd : ∀ x ∈ S, 2 ≤ deg G S x
  · have := order9_min_two sz hn hd; omega
  push Not at hd
  obtain ⟨x,hx,d⟩ := hd
  have e := erase_edges G hx
  have n : (S.erase x).card = 8 := by rw [card_erase_of_mem hx,sz]
  have cb := complete_bound G (S.erase x)
  rw [n] at cb
  refine ⟨by omega,fun h => ?_⟩
  have l : ¬ 24 ≤ edges G (S.erase x) := fun a => h _ (erase_subset _ _) n (ore_eight n a)
  omega

lemma refine_induction (eg : EGHyp) (P : VS → Prop)
    (her : ∀ {S T}, P S → T ⊆ S → P T) (a b : ℕ) (ba : b ≤ a) (ab : a + 4 ≤ 2*b)
    (base : ∀ S : VS, 6 ≤ S.card → S.card ≤ 9 → Short G S → P S →
      edges G S + b ≤ 4*S.card ∧ (9 ≤ S.card → edges G S + a ≤ 4*S.card))
    (h : Short G S) (hp : P S) (sz : 9 ≤ S.card) : edges G S + a ≤ 4*S.card := by
  · suffices aux : ∀ n, ∀ X : VS, X.card = n → 6 ≤ n → Short G X → P X →
        edges G X + b ≤ 4*n ∧ (9 ≤ n → edges G X + a ≤ 4*n) from
      (aux _ S rfl (by omega) h hp).2 sz
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro X rfl lo hX pX
      by_cases small : X.card ≤ 9
      · exact base X lo small hX pX
      suffices e : edges G X + a ≤ 4 * X.card by omega
      by_cases hd : ∀ x ∈ X, 5 ≤ deg G X x
      · obtain ⟨A,sa,B,sb,la,lb,ua,ub,s,e⟩ := cut_split eg (by omega) hX hd
        have l := (ih _ ua A rfl la (hX.sub sa) (her pX sa)).1
        have r := (ih _ ub B rfl lb (hX.sub sb) (her pX sb)).1
        omega
      push Not at hd
      obtain ⟨x,hx,d⟩ := hd
      have s := card_erase_of_mem hx
      have t := erase_subset x X
      have l := (ih (X.erase x).card (by omega) _ rfl (by omega) (hX.sub t) (her pX t)).2
        (by omega)
      have := erase_edges G hx; omega

theorem short_noHC (eg : EGHyp) (h : Short G S) (nh : NoHC G S) (sz : 9 ≤ S.card) :
    edges G S ≤ 4*S.card - 9 := by
  suffices edges G S + 9 ≤ 4*S.card by omega
  apply refine_induction eg (NoHC G) (fun a s _ t => a _ (t.trans s)) 9 7 (by decide) (by decide)
    _ h nh sz
  intro X lo hi sh no
  have cb := complete_bound G X
  interval_cases he : X.card
  · omega
  · omega
  · have := mt (ore_eight he) (no X (Subset.refl _) he); omega
  · have := (order9_bounds he (sh 9 le_rfl)).2 no; omega

theorem short_bip (eg : EGHyp) (h : Short G S) (b : Bip G S) (sz : 9 ≤ S.card) :
    edges G S ≤ 4*(S.card - 4) := by
  suffices edges G S + 16 ≤ 4*S.card by omega
  apply refine_induction eg (Bip G) (fun a s => a.sub s) 16 12 (by decide) (by decide) _ h b sz
  intro X lo hi _ bx
  have := bx.bound
  interval_cases he : X.card <;> omega

theorem short_small (eg : EGHyp) (h : Short G S) (lo : 9 ≤ S.card) (hi : S.card ≤ 13) :
    edges G S ≤ if S.card ≤ 10 then 4*S.card - 7 else 4*S.card - 9 := by
  by_cases nh : NoHC G S
  · have := short_noHC eg h nh lo; split <;> omega
  unfold NoHC at nh; push Not at nh
  obtain ⟨D,sub,sz,hc⟩ := nh
  have b := cut_bound G (A := S \ D) (B := D) (k := 1) (by
    intro x hx
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    exact h 9 le_rfl (external (hc a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne)
      sub (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 (mem_filter.mp ha).2 (mem_filter.mp hb).2))
  have e := split_sub G sub
  have c := complete_bound G D
  have r := complete_bound G (S \ D)
  rw [sz] at c
  rw [card_sdiff_of_subset sub,sz] at r b
  interval_cases he : S.card <;> norm_num at r b ⊢ <;> omega


/-! ## Interfaces for the two finite computations -/

def ChordRow (n a b : ℕ) [NeZero n] : Prop :=
  ∀ H : SimpleGraph (Fin n), ∀ [DecidableRel H.Adj],
    (∀ i, H.Adj i (i+1)) → (∀ k, 9 ≤ k → k < n → ¬ cycleGraph k ⊑ H) →
    H.edgeFinset.card ≤ a ∧
      ((∃ T : Finset (Fin n), T.card = 3 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        ∀ k, 7 ≤ k → k+2 < n → ¬ HasSimplePathIn H univ k i j) →
          H.edgeFinset.card ≤ b)

structure ChordCertHyp : Prop where
  chord_table_11 : ChordRow 11 17 16
  chord_table_12 : ChordRow 12 17 15
  chord_table_13 : ChordRow 13 16 15
  chord_table_14 : ChordRow 14 16 14

abbrev I := Fin 10
abbrev Mask := Finset I
abbrev Ten := SimpleGraph I
def parity (i : I) : Bool := decide (i.val % 2 = 1)
def part (b : Bool) : Mask := univ.filter fun i => parity i = b
def Pure (A : Mask) := ∃ b, A ⊆ part b
abbrev Dist (k : ℕ) (i j : I) := (i.val + k) % 10 = j.val ∨ (j.val + k) % 10 = i.val
def Hit (k : ℕ) (A B : Mask) := ∃ i ∈ A, ∃ j ∈ B, Dist k i j

def IsRegularForExpansion (H : Ten) :=
  (∀ i j, H.Adj i j → parity i ≠ parity j) ∧
  ∀ i j : I, i ≠ j →
    (parity i = parity j → HasSimplePathIn H univ 4 i j ∧ HasSimplePathIn H univ 6 i j) ∧
    (parity i ≠ parity j → HasSimplePathIn H univ 5 i j ∧ HasSimplePathIn H univ 7 i j)

def AdmissibleMask (H : Ten) [DecidableRel H.Adj] (A : Mask) :=
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ HasSimplePathIn H univ 7 i j) ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ v : I, HasSimplePathIn H (univ.erase v) 8 i j →
    (A.erase v).card ≤ deg H univ v)

-- The two new vertices are inr false and inr true, with no edge between them.
def adjoinTwo (H : Ten) (A B : Mask) : SimpleGraph (I ⊕ Bool) where
  Adj
    | .inl i, .inl j => H.Adj i j
    | .inl i, .inr b | .inr b, .inl i => i ∈ if b then B else A
    | .inr _, .inr _ => False
  symm := by constructor; rintro (i|i) (j|j) h <;> first | exact h | exact H.symm.symm _ _ h
  loopless := by constructor; rintro (i|i) <;> simp

def CompatibleMasks (H : Ten) (A B : Mask) := ¬ cycleGraph 9 ⊑ adjoinTwo H A B

def Partner (H : Ten) [DecidableRel H.Adj] (A B : Mask) :=
  B.card = 3 ∧ AdmissibleMask H B ∧ CompatibleMasks H A B

structure CertificatesAE (H : Ten) [DecidableRel H.Adj] : Prop where
  A : H.edgeFinset.card ≤ 19
  B : ∀ S : Mask, S.card = 4 → AdmissibleMask H S → ¬ Pure S → ∀ T, ¬ Partner H S T
  C : ∀ S : Mask, S.card = 4 → AdmissibleMask H S → ∀ b, S ⊆ part b →
      (∀ T : Mask, T.card = 4 → AdmissibleMask H T → T = S) ∧ Ind H (part (!b)) ∧
      (∀ T, Partner H S T → T ⊆ part b) ∧ orderedEdgesIn H S = 2 ∧
      3 ≤ ((univ \ S).filter fun v => ∀ i ∈ S, H.Adj v i).card
  D : ∀ S : Mask, S.card = 3 → AdmissibleMask H S → ¬ Pure S →
      (16 ≤ H.edgeFinset.card → ∀ T, ¬ Partner H S T) ∧
      ((∃ T, Partner H S T ∧ Pure T) → ∀ X Y, X = S ∨ Partner H S X →
        Y = S ∨ Partner H S Y → Hit 2 X Y)
  E : ∀ L M : Mask, L.card = 3 → M.card = 3 → AdmissibleMask H L → AdmissibleMask H M →
      L ⊆ part false → M ⊆ part true →
      (∃ A ⊆ part false, ∃ B ⊆ part true, Ind H A ∧ Ind H B ∧ 8 ≤ A.card + B.card) ∧
      (17 ≤ H.edgeFinset.card → ∀ Z : Mask, Z.card = 2 → AdmissibleMask H Z →
        (Pure Z → ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → HasSimplePathIn H univ 6 i j) ∧
        (¬ Pure Z → H.edgeFinset.card = 17 ∧ (∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Dist 5 i j) ∧
          ∀ T : Mask, T.card = 2 → AdmissibleMask H T → ¬ Pure T → T = Z))

structure C10CertHyp : Prop where
  c10_certificates_AE : ∀ (H : Ten) [DecidableRel H.Adj], (∀ i, H.Adj i (i+1)) →
    (¬ cycleGraph 9 ⊑ H) → IsRegularForExpansion H ∨ CertificatesAE H

structure Sparse (G : Graph) [DecidableRel G.Adj] : Prop where
  no : ¬ cycleGraph 9 ⊑ G
  alpha : ∀ A, Ind G A → A.card ≤ 12
  dense : ∀ A B : VS, Disjoint A B → A.card = 5 → B.card = 5 →
      Ind G A → Ind G B → crossEdges G A B < 22

lemma disjoint_sizes {W : Type} [DecidableEq W] {A B D : Finset W}
    (a : A ⊆ D) (b : B ⊆ D) (h : Disjoint A B) : A.card + B.card ≤ D.card :=
  (card_union_of_disjoint h).symm.trans_le (card_le_card (union_subset a b))

lemma pick {W : Type} {A : Finset W} (h : 2 ≤ A.card) (a : W) :
    ∃ b ∈ A, b ≠ a := by
  by_contra! hh
  have := card_le_one.mpr (show ∀ b ∈ A, ∀ c ∈ A, b = c from fun b hb c hc =>
    (hh b hb).trans (hh c hc).symm)
  omega

lemma two {W : Type} {A : Finset W} (h : 2 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb,ne⟩ := pick h a
  exact ⟨a,ha,b,hb,ne.symm⟩


/-! ## Shortest long cycles -/
def First (G : Graph) (S : VS) (n : ℕ) := ∀ m, 9 ≤ m → m < n → ¬ HasC G S m

lemma shortest (h : ¬ Short G S) : ∃ n, 9 ≤ n ∧ HasC G S n ∧ First G S n := by
  classical
  unfold Short at h; push Not at h
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun _ a b c => Nat.find_min h b ⟨a,c⟩⟩

lemma two_arcs (c : Cyc G S f) {i j : Fin n} (l : i.val < j.val) :
    HasSimplePathIn G (verts f) (j.val-i.val) (f i) (f j) ∧
    HasSimplePathIn G (verts f) (n+i.val-j.val) (f j) (f i) := by
  constructor
  · apply arc c _ _ (by omega)
    rw [Nat.add_sub_of_le l.le,Nat.mod_eq_of_lt j.isLt]
  · apply arc c _ _ (by omega)
    rw [show j.val + (n+i.val-j.val) = i.val+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

lemma min_pick {A : Finset (Fin n)} (h : 0 < A.card) :
    ∃ i ∈ A, ∀ j ∈ A.erase i, i.val < j.val := by
  let i := A.min' (card_pos.mp h)
  refine ⟨i,min'_mem _ _,fun j hj => ?_⟩
  exact lt_of_le_of_ne (min'_le A j (mem_of_mem_erase hj))
    (fun he => (mem_erase.mp hj).1 (Fin.ext he.symm))

lemma long_degree (c : Cyc G S f) (l : 11 ≤ n) (sh : First G S n)
    (hx : x ∈ S \ verts f) : deg G (verts f) x ≤ 3 := by
  rw [verts,deg_image G _ c.inj]
  let A := univ.filter fun i => G.Adj x (f i)
  have aux (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A) (ij : i.val < j.val) :
      (j.val-i.val ≤ 6 ∨ n ≤ j.val-i.val+2) ∧
      (n+i.val-j.val ≤ 6 ∨ n ≤ n+i.val-j.val+2) := by
    have bad {i j : Fin n} (a : i ∈ A) (b : j ∈ A) {k : ℕ}
        (p : HasSimplePathIn G (verts f) k (f i) (f j)) : k ≤ 6 ∨ n ≤ k+2 := by
      by_contra! h
      exact sh _ (by omega) h.2 (external p c.sub (mem_sdiff.mp hx).1
        (mem_sdiff.mp hx).2 (mem_filter.mp a).2 (mem_filter.mp b).2)
    exact ⟨bad hi hj (two_arcs c ij).1,bad hj hi (two_arcs c ij).2⟩
  change A.card ≤ 3
  by_contra! ha
  obtain ⟨i,hi,mi⟩ := min_pick (show 0 < A.card by omega)
  obtain ⟨j,hj,mj⟩ := min_pick (show 0 < (A.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨k,hk,mk⟩ := min_pick (show 0 < ((A.erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (((A.erase i).erase j).erase k).card by
    rw [card_erase_of_mem hk,card_erase_of_mem hj,card_erase_of_mem hi]; omega)
  have ij := mi _ hj
  have jk := mj _ hk
  have kr := mk _ hr
  have jb := mem_of_mem_erase hj
  have kb := mem_of_mem_erase (mem_of_mem_erase hk)
  have rb := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hr))
  have p := aux _ _ hi jb ij
  have q := aux _ _ hi kb (by omega)
  have r' := aux _ _ hi rb (by omega)
  have s := aux _ _ jb kb jk
  have t := aux _ _ jb rb (by omega)
  have w := aux _ _ kb rb kr
  grind only

lemma chordless (c : Cyc G S f) (l : 15 ≤ n) (sh : First G S n) :
    edges G (verts f) ≤ n := by
  have near (i j : Fin n) (ij : i.val < j.val) (a : G.Adj (f i) (f j)) :
      j.val = i.val+1 ∨ i.val+n = j.val+1 := by
    have e := closePath (hasSimplePathIn_mono c.sub (two_arcs c ij).1) a.symm
    have b := closePath (hasSimplePathIn_mono c.sub (two_arcs c ij).2) a
    have b1 : j.val-i.val+1 < 9 ∨ n ≤ j.val-i.val+1 := by
      by_contra! h; exact sh _ h.1 h.2 e
    have b2 : n+i.val-j.val+1 < 9 ∨ n ≤ n+i.val-j.val+1 := by
      by_contra! h; exact sh _ h.1 h.2 b
    omega
  have d (x : V) (hx : x ∈ verts f) : deg G (verts f) x ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [verts,deg_image G _ c.inj]
    let a : Fin n := ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩
    let b : Fin n := ⟨if i.val+1 = n then 0 else i.val+1, by split <;> omega⟩
    suffices (univ.filter fun j => G.Adj (f i) (f j)) ⊆ ({a,b} : Finset (Fin n)) from
      (card_le_card this).trans (by apply le_trans (card_insert_le _ _); simp)
    intro j hj
    have e := (mem_filter.mp hj).2
    simp only [mem_insert,mem_singleton,Fin.ext_iff,a,b]
    rcases lt_trichotomy i.val j.val with h|h|h
    · have := near _ _ h e; split_ifs <;> omega
    · exact (e.ne (congrArg f (Fin.ext h))).elim
    · have := near _ _ h e.symm; split_ifs <;> omega
  have b := cut_bound G d
  change orderedEdgesIn G (verts f) ≤ _ at b
  rw [← double,vc c.inj] at b
  omega

lemma row_bound [NeZero n] (c : Cyc G S f) (l : 11 ≤ n) (sh : First G S n)
    {a b : ℕ} (row : ChordRow n a b) : edges G (verts f) ≤ a ∧
    (edges G (verts f) ≤ b ∨ crossEdges G (S \ verts f) (verts f) ≤ (S \ verts f).card * 2) := by
  have cyc (i : Fin n) : (G.comap f).Adj i (i+1) := by
    have e : step i = i+1 := by
      apply Fin.ext
      change _ = (i.val + (1 : Fin n).val) % _
      rw [show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show (1:ℕ) < n by omega)]; rfl
    rw [← e]; exact c.adj _
  obtain ⟨h,t⟩ := row (G.comap f) cyc (fun m hm lt h => sh m hm lt (liftCopy _ c.inj c.mem
    (by omega) h))
  rw [← on_image G f c.inj] at h t
  refine ⟨h,or_iff_not_imp_right.mpr fun bad => t ?_⟩
  have ex : ∃ x ∈ S \ verts f, 3 ≤ deg G (verts f) x := by
    by_contra! hh; exact bad (cut_bound G (fun x hx => Nat.le_of_lt_succ (hh x hx)))
  obtain ⟨x,hx,hd⟩ := ex
  rw [verts,deg_image G f c.inj] at hd
  obtain ⟨T,st,sz⟩ := le_card_iff_exists_subset_card.mp hd
  refine ⟨T,sz,fun i hi j hj _ k hk lt p => sh _ (by omega) lt ?_⟩
  exact external (path_map f c.inj (fun i _ => vm f i) (fun _ _ h => h) p) c.sub
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 (mem_filter.mp (st hi)).2 (mem_filter.mp (st hj)).2

lemma remove_long (ch : ChordCertHyp) (c : Cyc G S f) (l : 11 ≤ n) (sh : First G S n) :
    let W := S \ verts f
    edges G S ≤ 17 + (n-11) + 3*W.card + edges G W ∧
    (n = 11 → edges G S ≤ 16 + 3*W.card + edges G W ∨
      edges G S ≤ 17 + 2*W.card + edges G W) ∧
    (n = 12 → edges G S ≤ 17 + 3*W.card + edges G W) := by
  intro W
  have p := split_sub G c.sub
  have d := cut_bound G (fun _ hx => long_degree c l sh hx)
  by_cases h : 15 ≤ n
  · have := chordless c h sh; unfold W; omega
  unfold W
  interval_cases n
  · have := row_bound c l sh ch.chord_table_11; omega
  · have := row_bound c l sh ch.chord_table_12; omega
  · have := row_bound c l sh ch.chord_table_13; omega
  · have := row_bound c l sh ch.chord_table_14; omega


/-! ## Ten-cycles, their external masks and maximality -/

abbrev Label := I → V
def mask (G : Graph) [DecidableRel G.Adj] (f : Label) (x : V) : Mask :=
  univ.filter (fun i => G.Adj x (f i))
def side (f : Label) (p : Bool) := (part p).image f
def MaxTen (G : Graph) [DecidableRel G.Adj] (S : VS) (f : Label) :=
  Cyc G S f ∧ ∀ g : Label, Cyc G S g → edges G (verts g) ≤ edges G (verts f)
def Reg (G : Graph) (f : Label) := IsRegularForExpansion (G.comap f)
def NoReg (G : Graph) := ∀ f : Label, Cyc G univ f → ¬ Reg G f

variable {f : Label} {p : Bool} {A B : Mask}

lemma mm {i : I} : i ∈ mask G f x ↔ G.Adj x (f i) := by simp [mask]
lemma mc (c : Cyc G S f) (x : V) : (mask G f x).card = deg G (verts f) x :=
  (deg_image G f c.inj univ x).symm
lemma ec (c : Cyc G S f) : (G.comap f).edgeFinset.card = edges G (verts f) :=
  (on_image G f c.inj).symm
lemma pm {i : I} : i ∈ part p ↔ parity i = p := by simp [part]
lemma pc (p : Bool) : (part p).card = 5 := by cases p <;> decide
lemma pd (p : Bool) : Disjoint (part p) (part (!p)) := by
  rw [Finset.disjoint_left]; intro i hi hj; rw [pm] at hi hj; simp [hi] at hj
lemma sc (c : Cyc G S f) (p : Bool) : (side f p).card = 5 := by
  rw [side,card_image_of_injective _ c.inj,pc]
lemma su (f : Label) (p : Bool) : side f p ∪ side f (!p) = verts f := by
  rw [side,side,← image_union,verts]
  congr 1; ext i; simp [pm]; cases p <;> cases parity i <;> simp
lemma sd (c : Cyc G S f) (p : Bool) : Disjoint (side f p) (side f (!p)) := by
  rw [Finset.disjoint_left]; intro x h k
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,e⟩ := mem_image.mp k
  exact Finset.disjoint_left.mp (pd p) hi (c.inj e ▸ hj)

lemma maximal (h : HasC G S 10) : ∃ f, MaxTen G S f :=
  maximize (Cyc G S) (fun g : Label => edges G (verts g)) h

lemma classify (sp : Sparse G) (cert : C10CertHyp) (c : Cyc G S f) :
    Reg G f ∨ CertificatesAE (G.comap f) :=
  cert.c10_certificates_AE _ c.ten (fun h => noNine sp.no S
    (liftCopy f c.inj c.mem (by decide) h))

lemma exceptional (sp : Sparse G) (cert : C10CertHyp) (nr : NoReg G) (c : Cyc G S f) :
    CertificatesAE (G.comap f) :=
  (classify sp cert c).resolve_left (nr f (c.mono (subset_univ _)))

lemma compatible (sp : Sparse G) (c : Cyc G S f)
    (hx : x ∉ verts f) (hy : y ∉ verts f) (ne : x ≠ y)
    (a : A ⊆ mask G f x) (b : B ⊆ mask G f y) : CompatibleMasks (G.comap f) A B := by
  let q : I ⊕ Bool → V := Sum.elim f (fun z => if z then y else x)
  have qi : Function.Injective q := by
    have xi : ∀ i, f i ≠ x := fun i h => hx (h ▸ vm f i)
    have yi : ∀ i, f i ≠ y := fun i h => hy (h ▸ vm f i)
    rintro (i|(_|_)) (j|(_|_)) e <;> simp [q] at e ⊢
    all_goals first | exact c.inj e | grind
  have m : adjoinTwo (G.comap f) A B ⊑ G := by
    refine ⟨⟨⟨q,?_⟩,qi⟩⟩
    rintro (i|(_|_)) (j|(_|_)) h <;>
      first | exact h | exact mm.mp (a h) | exact mm.mp (b h) |
        exact (mm.mp (a h)).symm | exact (mm.mp (b h)).symm | exact False.elim h
  exact fun h => sp.no (h.trans m)

lemma swap_gain (c : Cyc G S f) (hx : x ∉ verts f) (v : I) :
    let D := (verts f).erase (f v)
    edges G (insert x D) + deg (G.comap f) univ v =
      edges G (verts f) + ((mask G f x).erase v).card := by
  intro D
  have o : x ∉ D := fun h => hx (mem_of_mem_erase h)
  have h1 := erase_edges G (vm f v)
  have h2 := erase_edges G (mem_insert_self x D)
  rw [erase_insert o,show deg G (insert x D) x = deg G D x by simp [deg,filter_insert]] at h2
  have eq : D = (univ.erase v).image f := by
    ext z
    have hi := c.inj
    simp [D,verts]; grind [Function.Injective]
  have d : deg G D x = ((mask G f x).erase v).card := by
    rw [eq,deg_image G _ c.inj]
    apply congrArg Finset.card; ext i; simp [mm,and_comm]
  have e : deg G (verts f) (f v) = deg (G.comap f) univ v := deg_image G f c.inj univ _
  change edges G (verts f) = edges G D + _ at h1
  omega

lemma admissible (sp : Sparse G) (m : MaxTen G S f) (hx : x ∈ S \ verts f)
    (a : A ⊆ mask G f x) : AdmissibleMask (G.comap f) A := by
  have c := m.1
  obtain ⟨xs,xo⟩ := mem_sdiff.mp hx
  constructor
  · intro i hi j hj _ p
    exact sp.no (cycle9_of_ext1_path7 xo (mm.mp (a hi)) (mm.mp (a hj))
      (path_map f c.inj (fun _ _ => vm f _) (fun _ _ h => h) p))
  intro i hi j hj _ v path
  let D := (verts f).erase (f v)
  have p : HasSimplePathIn G D 8 (f i) (f j) :=
    path_map f c.inj (fun w hw => mem_erase.mpr ⟨c.inj.ne (mem_erase.mp hw).1,vm _ _⟩)
      (fun _ _ h => h) path
  have o : x ∉ D := fun h => xo (mem_of_mem_erase h)
  obtain ⟨g,r⟩ := external p (subset_insert x D) (mem_insert_self x D) o
    (mm.mp (a hi)) (mm.mp (a hj))
  have s : insert x D ⊆ S := insert_subset xs ((erase_subset _ _).trans c.sub)
  have eq : verts g = insert x D := eq_of_subset_of_card_le r.sub (by
    rw [vc r.inj,card_insert_of_notMem o,show D.card = 9 by
      unfold D; rw [card_erase_of_mem (vm f v),vc c.inj]])
  have e := m.2 g (r.mono s)
  rw [eq] at e
  have l := swap_gain c xo v
  have h := card_le_card (erase_subset_erase v a)
  change edges G (insert x D) + _ = _ at l
  omega

lemma dist_path (c : Cyc G S f) {i j : I} (hk : k < 10) (h : Dist k i j) :
    HasSimplePathIn G (verts f) k (f i) (f j) :=
  h.elim (arc c _ _ hk) (fun a => hasSimplePathIn_symm (arc c _ _ hk a))

lemma shift_bound {D : Mask} {d : I} (a : A ⊆ D) (b : B ⊆ D)
    (s : ∀ i ∈ D, i + d ∈ D) (h : ∀ i ∈ A, i+d ∉ B) : A.card + B.card ≤ D.card := by
  let g := fun i : I => i+d
  have hi : Function.Injective g := fun _ _ e => add_right_cancel e
  rw [← card_image_of_injective A hi]
  apply disjoint_sizes (image_subset_iff.mpr fun _ i => s _ (a i)) b
  rw [Finset.disjoint_left]; intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact h i hi

lemma mask_five (sp : Sparse G) (c : Cyc G S f) (xo : x ∉ verts f)
    (hd : 5 ≤ (mask G f x).card) : ∃ p, mask G f x = part p := by
  let A := mask G f x
  have no (i : I) (hi : i ∈ A) : i+3 ∉ A := by
    intro hj
    exact sp.no (cycle9_of_ext1_path7 xo (mm.mp hi) (mm.mp hj)
      (dist_path c (by decide) ((by decide : ∀ a : I, Dist 7 a (a+3)) i)))
  let B := A.image (· + 3)
  have d : Disjoint A B := by
    rw [disjoint_right]; intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact no _ hi
  have sz : B.card = A.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have le := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint d,sz,Fintype.card_fin] at le
  change 5 ≤ A.card at hd
  have eq : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_union_of_disjoint d,sz,card_univ,Fintype.card_fin];omega)
  have cl (i : I) (hi : i ∈ A) : i+6 ∈ A := by
    have w : i+6 ∈ A ∪ B := eq.symm ▸ mem_univ _
    rcases mem_union.mp w with h|h
    · exact h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have e' : j = i+3 := add_right_cancel (show j+3 = i+3+3 by rw [e,add_assoc];rfl)
    exact (no _ hi (e' ▸ hj)).elim
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  refine ⟨parity a, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    have r : ∀ i j : I, parity j = parity i →
        j = i ∨ j = i+6 ∨ j = i+6+6 ∨ j = i+6+6+6 ∨ j = i+6+6+6+6 := by decide
    have h1 := cl _ ha
    have h2 := cl _ h1
    have h3 := cl _ h2
    have h4 := cl _ h3
    rcases r a j (pm.mp hj) with rfl|rfl|rfl|rfl|rfl <;> assumption
  · rw [pc]; change A.card ≤ 5; omega

end R3C9BranchB


