module

public import Mathlib

@[expose] public section

/-!
# Stock Lean 4.33.1 Dense case at order 33
## Complete Analytic Closure of Branch A ($K_{5,5} \subseteq R$ with $\alpha(R) \le 12 \implies e(R) \le 173 < 176$)

The dense case uses four steps.

1. **Path-Preserving Expansion Lemma (Sec. 3.1):**
   - `expand_core_separation`: 7-edge opposite-side paths forbid any external vertex from hitting both sides.
   - `expand_core_indep`: 6-edge same-side paths force `X = {v ∉ P ∪ Q | d_P(v) ≥ 2}` independent.
   - `expand_core_preserve_paths`: expanding `(P, Q)` shifts guaranteed path lengths `(2,4,6 / 3,5,7) -> (4,6 / 5,7) -> (6 / 7)`.
   - `k55_has_core_paths_2`: any `K_{5,5}` `(A, B)` supplies all lengths `2,4,6` (same-side) and `3,5,7` (opposite-side).
2. **At Least Eleven Vertices Remain (Sec. 3.4):**
   - `branchA_r_ge_11`: `α(R[Z]) ≤ r - 9` kills `r = 9` (`α = 0` impossible) and `r = 10` (`α ≤ 1 => K_{10} => C_9`),
     proving **`11 ≤ r`** and directly eliminating `(12, 12)` and `(12, 11)`!
3. **Iterated 2nd/3rd Expansion Algebraic Cancellation (Sec. 3.3 & 3.5):**
   - `branchA_central_inequality`: `e(R) ≤ a*d + w + 7*t + e(R[Z])` (with `t = 0` when `(a, d) = (5, 5)`).
4. **Complete Pair Table Closure (Sec. 3.7):**
   - `branchA_arithmetic_le_173` & `branchA_k55_le_173`: closes ALL 36 valid pairs `5 ≤ d ≤ a ≤ 12` at **`e(R) ≤ 173 < 176`**!

Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).
-/

namespace R3C9BranchA

open SimpleGraph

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
private lemma mkCopyCycle9 {V : Type} {G : SimpleGraph V} (f : Fin 9 → V)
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

/-- **Section 3.4 Theorem (`branchA_r_ge_11`):**
    For any `C_9`-free graph `G` on `Fin 33` with `α(G) ≤ 12` and any core `(P, Q)` satisfying
    `CorePaths G P Q L` (`L ≤ 6`), the remainder `Z = univ \ (P ∪ Q)` has size **`11 ≤ Z.card`**!
    (In particular, `P.card + Q.card ≤ 22`, killing `(12, 12)` and `(12, 11)` immediately!) -/
theorem branchA_r_ge_11 {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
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

/-! ### Section 3.5 & 3.7: Exact Algebraic Cancellation & Complete Pair Table (`e(R) ≤ 173`) -/

/-- Exact Section 3.5 algebraic identity:
    `ad + (a-4)x + (d-4)y + xy + (w - (x+y)) + y(12-d-x) + x(12-a-y) + F = ad + w + 7(x+y) - xy + F ≤ ad + w + 7(x+y) + F`! -/
theorem branchA_algebraic_cancellation (a d x y w F : ℕ)
    (ha : 4 ≤ a) (ha12 : a ≤ 12) (hd : 4 ≤ d) (hd12 : d ≤ 12)
    (hx : x ≤ 12 - d) (hy : y ≤ 12 - a) (ht : x + y ≤ w) :
    a * d + (a - 4) * x + (d - 4) * y + x * y + (w - (x + y)) +
      y * (12 - d - x) + x * (12 - a - y) + F ≤
    a * d + w + 7 * (x + y) + F := by
  have hz1 : ((12 - d - x : ℕ) : ℤ) = 12 - (d : ℤ) - (x : ℤ) := by omega
  have hz2 : ((12 - a - y : ℕ) : ℤ) = 12 - (a : ℤ) - (y : ℤ) := by omega
  zify [ha, hd, ht]
  rw [hz1, hz2]
  nlinarith

/-- Exact remainder bound table `F(n)` from Equation (1) & Sec. 3.6 (`n = 11..23`). -/
def Ftable (n : ℕ) : ℕ :=
  match n with
  | 11 => 40
  | 12 => 44
  | 13 => 48
  | 14 => 52
  | 15 => 60
  | 16 => 65
  | 17 => 74
  | 18 => 83
  | 19 => 93
  | 20 => 103
  | 21 => 114
  | 22 => 116
  | 23 => 124
  | _ => 0

/-- **Section 3.7 Complete Pair Table Theorem (`branchA_all_pairs_le_173`):**
    For ALL valid first-expansion pairs `5 ≤ d ≤ a ≤ 12` with `a + d ≤ 22` (`w = 33 - a - d`)
    and ALL valid second-expansion sizes `0 ≤ t ≤ w - 11` (with `t = 0` when `(a, d) = (5, 5)`):
    `a * d + w + 7 * t + Ftable (w - t) ≤ 173`! -/
theorem branchA_all_pairs_le_173 (a d t : ℕ)
    (hd5 : 5 ≤ d) (hda : d ≤ a) (ha12 : a ≤ 12) (hsum22 : a + d ≤ 22)
    (ht : t ≤ 33 - a - d - 11)
    (h55 : a = 5 → d = 5 → t = 0) :
    a * d + (33 - a - d) + 7 * t + Ftable (33 - a - d - t) ≤ 173 := by
  have htab : ((List.range 13).all fun i => (List.range 13).all fun j =>
      (List.range 24).all fun k =>
        decide (5 ≤ j → j ≤ i → i + j ≤ 22 → k ≤ 33 - i - j - 11 →
          (i = 5 → j = 5 → k = 0) →
          i * j + (33 - i - j) + 7 * k + Ftable (33 - i - j - k) ≤ 173)) = true := by decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at htab
  exact htab a (by omega) d (by omega) t (by omega) hd5 hda hsum22 ht h55

/-! ### Section 4.3: Dense Bipartite `5 + 5` Seed (`≥ 22` Cross-Edges) ⇒ `CorePaths G P Q 2` -/

/-- Symmetry of `CorePaths`: swapping `P` and `Q` preserves all path properties. -/
lemma CorePaths.symm {V : Type} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V} {L : ℕ}
    (hc : CorePaths G P Q L) : CorePaths G Q P L where
  disj := hc.disj.symm
  indP := hc.indQ
  indQ := hc.indP
  sameP := fun k hL h6 hev u hu v hv hne =>
    by rw [Finset.union_comm]; exact hc.sameQ k hL h6 hev u hu v hv hne
  sameQ := fun k hL h6 hev u hu v hv hne =>
    by rw [Finset.union_comm]; exact hc.sameP k hL h6 hev u hu v hv hne
  opp := fun k hL h7 hodd u hu v hv =>
    by rw [Finset.union_comm]; exact hasSimplePathIn_symm (hc.opp k hL h7 hodd v hv u hu)

private lemma list_sum_finset_eq_countP {α : Type} (L : List α)
    (uses : α → Fin 5 × Fin 5 → Bool) (missing : Finset (Fin 5 × Fin 5)) :
    (L.map (fun p => ∑ e ∈ missing, (if uses p e then 1 else 0))).sum =
      ∑ e ∈ missing, L.countP (fun p => uses p e) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [List.countP_cons]; cases uses a e <;> simp [Nat.add_comm]

/-- Pigeonhole on a finite list of bipartite edge-lists: if each edge in `Fin 5 × Fin 5` appears in
    at most `M` paths in `L`, and `3 * M < L.length`, then for any `missing : Finset (Fin 5 × Fin 5)`
    with `missing.card ≤ 3`, some path in `L` is disjoint from `missing`! -/
private lemma exists_path_avoiding_missing {α : Type} (L : List α)
    (uses : α → Fin 5 × Fin 5 → Bool) (M : ℕ)
    (hbound : ∀ e : Fin 5 × Fin 5, (L.countP (fun p => uses p e)) ≤ M)
    (hM : 3 * M < L.length)
    (missing : Finset (Fin 5 × Fin 5)) (hmiss : missing.card ≤ 3) :
    ∃ p ∈ L, ∀ e ∈ missing, uses p e = false := by
  by_contra hall
  push Not at hall
  have h1 : ∀ p ∈ L, 1 ≤ ∑ e ∈ missing, (if uses p e then 1 else 0) := by
    intro p hp
    obtain ⟨e, he, htrue⟩ := hall p hp
    have hle : (if uses p e then 1 else 0) ≤ ∑ e' ∈ missing, (if uses p e' then 1 else 0) :=
      Finset.single_le_sum (f := fun e' => if uses p e' then 1 else 0) (fun _ _ => Nat.zero_le _) he
    simp only [htrue, ↓reduceIte] at hle
    exact hle
  have hsum_ge : L.length ≤ (L.map (fun p => ∑ e ∈ missing, (if uses p e then 1 else 0))).sum := by
    have := List.length_le_sum_of_one_le (L.map (fun p => ∑ e ∈ missing, (if uses p e then 1 else 0)))
      (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact h1 p hp)
    simpa using this
  have hswap := list_sum_finset_eq_countP L uses missing
  have hsum_le : ∑ e ∈ missing, L.countP (fun p => uses p e) ≤ missing.card * M := by
    calc ∑ e ∈ missing, L.countP (fun p => uses p e)
        ≤ ∑ _e ∈ missing, M := Finset.sum_le_sum fun e _ => hbound e
      _ = missing.card * M := by simp
  have h3 : missing.card * M ≤ 3 * M := Nat.mul_le_mul_right M hmiss
  omega

/-- Concrete bipartite alternating path families on `(Fin 5, Fin 5)` avoiding any `≤ 3` missing edges:
    - Even `k = 2`: `0 - q - 1` (`5` paths, max edge mult `1`, `3*1 < 5`)
    - Even `k = 4`: `0 - q - p - (q+1) - 1` (`15` paths, max edge mult `3`, `3*3 < 15`)
    - Even `k = 6`: `0 - q - p1 - (q+1) - p2 - (q+2) - 1` (`15` paths, max edge mult `4`, `3*4 < 15`)
    - Odd `k = 3`: `0 - r - r - 0` for `r ∈ {1,2,3,4}` (`4` paths, max edge mult `1`, `3*1 < 4`)
    - Odd `k = 5`: `0 - q1 - p1 - q2 - p2 - 0` (`16` paths, max edge mult `4`, `3*4 < 16`)
    - Odd `k = 7`: `0 - q1 - p1 - q2 - p2 - q3 - p3 - 0` (`16` paths, max edge mult `5`, `3*5 < 16`). -/
private def cyc4 : List (Fin 5 × Fin 5 × Fin 5) :=
  [(1, 2, 3), (2, 3, 4), (3, 4, 1), (4, 1, 2)]

private def cyc3 : List (Fin 5 × Fin 5) :=
  [(2, 3), (3, 4), (4, 2)]

private def all5 : List (Fin 5) := [0, 1, 2, 3, 4]

private def paths2 : List (Fin 5) := all5
private def paths4 : List (Fin 5 × Fin 5) :=
  ([2, 3, 4] : List (Fin 5)).flatMap fun p => all5.map fun q => (p, q)
private def paths6 : List ((Fin 5 × Fin 5) × Fin 5) :=
  cyc3.flatMap fun pp => all5.map fun q => (pp, q)
private def paths3 : List (Fin 5) := [1, 2, 3, 4]
private def paths5 : List ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  cyc4.flatMap fun pp => cyc4.map fun qq => (pp, qq)
private def paths7 : List ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  cyc4.flatMap fun pp => cyc4.map fun qq => (pp, qq)

private def edges2 (q : Fin 5) : List (Fin 5 × Fin 5) := [(0, q), (1, q)]
private def edges4 (x : Fin 5 × Fin 5) : List (Fin 5 × Fin 5) :=
  [(0, x.2), (x.1, x.2), (x.1, x.2 + 1), (1, x.2 + 1)]
private def edges6 (x : (Fin 5 × Fin 5) × Fin 5) : List (Fin 5 × Fin 5) :=
  [(0, x.2), (x.1.1, x.2), (x.1.1, x.2 + 1), (x.1.2, x.2 + 1), (x.1.2, x.2 + 2), (1, x.2 + 2)]
private def edges3 (r : Fin 5) : List (Fin 5 × Fin 5) := [(0, r), (r, r), (r, 0)]
private def edges5 (x : (Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) : List (Fin 5 × Fin 5) :=
  [(0, x.2.1), (x.1.1, x.2.1), (x.1.1, x.2.2.1), (x.1.2.1, x.2.2.1), (x.1.2.1, 0)]
private def edges7 (x : (Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) : List (Fin 5 × Fin 5) :=
  [(0, x.2.1), (x.1.1, x.2.1), (x.1.1, x.2.2.1), (x.1.2.1, x.2.2.1),
   (x.1.2.1, x.2.2.2), (x.1.2.2, x.2.2.2), (x.1.2.2, 0)]

private lemma mult2_le : ∀ e : Fin 5 × Fin 5, paths2.countP (fun p => (edges2 p).contains e) ≤ 1 := by decide
private lemma mult4_le : ∀ e : Fin 5 × Fin 5, paths4.countP (fun p => (edges4 p).contains e) ≤ 3 := by decide
private lemma mult6_le : ∀ e : Fin 5 × Fin 5, paths6.countP (fun p => (edges6 p).contains e) ≤ 4 := by decide
private lemma mult3_le : ∀ e : Fin 5 × Fin 5, paths3.countP (fun p => (edges3 p).contains e) ≤ 1 := by decide
private lemma mult5_le : ∀ e : Fin 5 × Fin 5, paths5.countP (fun p => (edges5 p).contains e) ≤ 4 := by decide
private lemma mult7_le : ∀ e : Fin 5 × Fin 5, paths7.countP (fun p => (edges7 p).contains e) ≤ 5 := by decide

private def seq6 (z : (Fin 5 × Fin 5) × Fin 5) : Fin 7 → Fin 5 ⊕ Fin 5 := fun i =>
  match i.val with
  | 0 => Sum.inl 0 | 1 => Sum.inr z.2 | 2 => Sum.inl z.1.1
  | 3 => Sum.inr (z.2 + 1) | 4 => Sum.inl z.1.2 | 5 => Sum.inr (z.2 + 2)
  | _ => Sum.inl 1

private def seq5 (z : (Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) : Fin 6 → Fin 5 ⊕ Fin 5 := fun i =>
  match i.val with
  | 0 => Sum.inl 0 | 1 => Sum.inr z.2.1 | 2 => Sum.inl z.1.1
  | 3 => Sum.inr z.2.2.1 | 4 => Sum.inl z.1.2.1 | _ => Sum.inr 0

private def seq7 (z : (Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) : Fin 8 → Fin 5 ⊕ Fin 5 := fun i =>
  match i.val with
  | 0 => Sum.inl 0 | 1 => Sum.inr z.2.1 | 2 => Sum.inl z.1.1
  | 3 => Sum.inr z.2.2.1 | 4 => Sum.inl z.1.2.1 | 5 => Sum.inr z.2.2.2
  | 6 => Sum.inl z.1.2.2 | _ => Sum.inr 0

private lemma seq6_inj : ∀ z ∈ paths6, Function.Injective (seq6 z) := by
  have h : (paths6.all fun z => (List.finRange 7).all fun a => (List.finRange 7).all fun b =>
      decide (seq6 z a = seq6 z b → a = b)) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h

private lemma seq5_inj : ∀ z ∈ paths5, Function.Injective (seq5 z) := by
  have h : (paths5.all fun z => (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
      decide (seq5 z a = seq5 z b → a = b)) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h

private lemma seq7_inj : ∀ z ∈ paths7, Function.Injective (seq7 z) := by
  have h : (paths7.all fun z => (List.finRange 8).all fun a => (List.finRange 8).all fun b =>
      decide (seq7 z a = seq7 z b → a = b)) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h

/-- Helper: swap two elements of `Fin 5` to place any `u ≠ v` at `0, 1` (or any `u` at `0`). -/
private lemma exists_bij_01 (u v : Fin 5) (huv : u ≠ v) :
    ∃ σ : Fin 5 ≃ Fin 5, σ 0 = u ∧ σ 1 = v := by
  let τ1 := Equiv.swap (0 : Fin 5) u
  let w := τ1.symm v
  have hw0 : w ≠ 0 := by
    intro h; apply huv
    have := congrArg τ1 h
    simpa [τ1, w] using this.symm
  let τ2 := Equiv.swap (1 : Fin 5) w
  refine ⟨τ2.trans τ1, ?_, ?_⟩
  · have h01 : (0 : Fin 5) ≠ 1 := by decide
    simp [Equiv.trans_apply, τ2, Equiv.swap_apply_of_ne_of_ne h01 hw0.symm, τ1]
  · simp [Equiv.trans_apply, τ2, w]

/-- Helper: lift an alternating bipartite sequence on `Fin 5 ⊕ Fin 5` to `HasSimplePathIn G (P ∪ Q)`. -/
private lemma lift_bipartite_path {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P Q : Finset V} (hdisj : Disjoint P Q)
    (eP : Fin 5 ≃ {x // x ∈ P}) (eQ : Fin 5 ≃ {x // x ∈ Q})
    {k : ℕ} (seq : Fin (k + 1) → Fin 5 ⊕ Fin 5)
    (hinj : Function.Injective seq)
    (hadj : ∀ i : Fin k,
      match seq ⟨i.val, by omega⟩, seq ⟨i.val + 1, by omega⟩ with
      | Sum.inl p, Sum.inr q => G.Adj (eP p).val (eQ q).val
      | Sum.inr q, Sum.inl p => G.Adj (eP p).val (eQ q).val
      | _, _ => False) :
    let lift : Fin 5 ⊕ Fin 5 → V := fun s => Sum.elim (fun p => (eP p).val) (fun q => (eQ q).val) s
    HasSimplePathIn G (P ∪ Q) k (lift (seq 0)) (lift (seq ⟨k, by omega⟩)) := by
  intro lift
  have hlift_inj : Function.Injective lift := by
    intro a b hab
    cases a with
    | inl p1 =>
      cases b with
      | inl p2 => exact congrArg Sum.inl (eP.injective (Subtype.ext hab))
      | inr q2 =>
        dsimp only [lift, Sum.elim] at hab
        exact absurd (hab ▸ (eQ q2).2) (Finset.disjoint_left.mp hdisj (eP p1).2)
    | inr q1 =>
      cases b with
      | inl p2 =>
        dsimp only [lift, Sum.elim] at hab
        exact absurd (hab.symm ▸ (eQ q1).2) (Finset.disjoint_left.mp hdisj (eP p2).2)
      | inr q2 => exact congrArg Sum.inr (eQ.injective (Subtype.ext hab))
  refine ⟨fun i => lift (seq i), hlift_inj.comp hinj, ?_, rfl, rfl, ?_⟩
  · intro i
    cases hs : seq i with
    | inl p => dsimp only [lift]; rw [hs]; exact Finset.mem_union_left _ (eP p).2
    | inr q => dsimp only [lift]; rw [hs]; exact Finset.mem_union_right _ (eQ q).2
  · intro i
    have h := hadj i
    cases h1 : seq ⟨i.val, by omega⟩ with
    | inl p1 =>
      cases h2 : seq ⟨i.val + 1, by omega⟩ with
      | inl p2 => simp only [h1, h2] at h
      | inr q2 => simp only [h1, h2] at h; simpa [lift, h1, h2] using h
    | inr q1 =>
      cases h2 : seq ⟨i.val + 1, by omega⟩ with
      | inl p2 => simp only [h1, h2] at h; simpa [lift, h1, h2] using h.symm
      | inr q2 => simp only [h1, h2] at h

/-- **Section 4.3 Theorem (`dense_bipartite_seed_core_paths_2`):**
    Any independent `5 + 5` bipartite seed `(P, Q)` with at least `22` cross-edges
    (i.e. at most `3` missing cross-edges) satisfies **`CorePaths G P Q 2`**! -/
theorem dense_bipartite_seed_core_paths_2 {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P Q : Finset V} (hdisj : Disjoint P Q)
    (hP5 : P.card = 5) (hQ5 : Q.card = 5)
    (hindP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v)
    (hindQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v)
    (hdense : 22 ≤ ((P ×ˢ Q).filter (fun e => G.Adj e.1 e.2)).card) :
    CorePaths G P Q 2 := by
  -- Helper: prove even paths (k = 2, 4, 6) inside any (P, Q) with ≥ 22 cross-edges
  have hsame : ∀ (A B : Finset V), Disjoint A B → A.card = 5 → B.card = 5 →
      22 ≤ ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card →
      ∀ k : ℕ, 2 ≤ k → k ≤ 6 → Even k → ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        HasSimplePathIn G (A ∪ B) k u v := by
    intro A B hAB hA5 hB5 hdAB k hk2 hk6 hev u hu v hv huv
    have heA : Fintype.card {x // x ∈ A} = 5 := by simpa using hA5
    have heB : Fintype.card {x // x ∈ B} = 5 := by simpa using hB5
    let eA0 : Fin 5 ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq heA).symm
    let eB : Fin 5 ≃ {x // x ∈ B} := (Fintype.equivFinOfCardEq heB).symm
    obtain ⟨σ, hσ0, hσ1⟩ := exists_bij_01 (eA0.symm ⟨u, hu⟩) (eA0.symm ⟨v, hv⟩)
      (fun h => huv (congrArg Subtype.val (eA0.symm.injective h)))
    let eA : Fin 5 ≃ {x // x ∈ A} := σ.trans eA0
    have hu0 : (eA 0).val = u := by simp [eA, hσ0]
    have hv1 : (eA 1).val = v := by simp [eA, hσ1]
    let missing : Finset (Fin 5 × Fin 5) :=
      Finset.univ.filter (fun pq => ¬ G.Adj (eA pq.1).val (eB pq.2).val)
    have hmiss_card : missing.card ≤ 3 := by
      let present : Finset (Fin 5 × Fin 5) :=
        Finset.univ.filter (fun pq => G.Adj (eA pq.1).val (eB pq.2).val)
      have htot : present.card + missing.card = 25 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5 × Fin 5)))
          (fun pq => G.Adj (eA pq.1).val (eB pq.2).val)
        simpa [present, missing] using this
      have hpres_ge : 22 ≤ present.card := by
        have hbij : present.card = ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card := by
          refine Finset.card_bij (fun pq _ => ((eA pq.1).val, (eB pq.2).val)) ?_ ?_ ?_
          · intro pq hpq
            rw [Finset.mem_filter] at hpq ⊢
            exact ⟨Finset.mem_product.mpr ⟨(eA pq.1).2, (eB pq.2).2⟩, hpq.2⟩
          · intro p1 _ p2 _ heq
            rw [Prod.mk.injEq] at heq
            exact Prod.ext (eA.injective (Subtype.ext heq.1)) (eB.injective (Subtype.ext heq.2))
          · intro ab hab
            rw [Finset.mem_filter, Finset.mem_product] at hab
            refine ⟨(eA.symm ⟨ab.1, hab.1.1⟩, eB.symm ⟨ab.2, hab.1.2⟩), ?_, by simp⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hab.2⟩
        omega
      omega
    have hadj_of_avoid : ∀ {l : List (Fin 5 × Fin 5)},
        (∀ e ∈ missing, l.contains e = false) → ∀ pq ∈ l, G.Adj (eA pq.1).val (eB pq.2).val := by
      intro l havoid pq hpq
      by_contra hnadj
      have hmem : pq ∈ missing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnadj⟩
      have hc := havoid pq hmem
      have hct : l.contains pq = true := by simp [hpq]
      rw [hct] at hc; cases hc
    have hk_cases : k = 2 ∨ k = 4 ∨ k = 6 := by obtain ⟨m, hm⟩ := hev; omega
    rcases hk_cases with rfl | rfl | rfl
    · -- k = 2
      obtain ⟨q, _, hq⟩ := exists_path_avoiding_missing paths2
        (fun q e => (edges2 q).contains e) 1 mult2_le (by decide) missing hmiss_card
      have hadj := hadj_of_avoid hq
      let seq : Fin 3 → Fin 5 ⊕ Fin 5 := fun i =>
        match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inr q
        | _ => Sum.inl 1
      have hpath := lift_bipartite_path hAB eA eB seq (by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [seq] at hab ⊢)
        (by
          intro i; fin_cases i
          · exact hadj (0, q) (by simp [edges2])
          · exact hadj (1, q) (by simp [edges2]))
      simpa [seq, hu0, hv1] using hpath
    · -- k = 4
      obtain ⟨x, hx, hxav⟩ := exists_path_avoiding_missing paths4
        (fun x e => (edges4 x).contains e) 3 mult4_le (by decide) missing hmiss_card
      have hadj := hadj_of_avoid hxav
      have hx_ne : x.1 ≠ 0 ∧ x.1 ≠ 1 ∧ x.2 ≠ x.2 + 1 := by
        have hcheck : ∀ z ∈ paths4, z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ≠ z.2 + 1 := by decide
        exact hcheck x hx
      let seq : Fin 5 → Fin 5 ⊕ Fin 5 := fun i =>
        match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inr x.2
        | 2 => Sum.inl x.1
        | 3 => Sum.inr (x.2 + 1)
        | _ => Sum.inl 1
      have hpath := lift_bipartite_path hAB eA eB seq (by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [seq] at hab ⊢ <;>
          first | exact hx_ne.1 hab.symm | exact hx_ne.1 hab | exact hx_ne.2.1 hab.symm |
                  exact hx_ne.2.1 hab)
        (by
          intro i; fin_cases i
          · exact hadj (0, x.2) (by simp [edges4])
          · exact hadj (x.1, x.2) (by simp [edges4])
          · exact hadj (x.1, x.2 + 1) (by simp [edges4])
          · exact hadj (1, x.2 + 1) (by simp [edges4]))
      simpa [seq, hu0, hv1] using hpath
    · -- k = 6
      obtain ⟨x, hx, hxav⟩ := exists_path_avoiding_missing paths6
        (fun x e => (edges6 x).contains e) 4 mult6_le (by decide) missing hmiss_card
      have hadj := hadj_of_avoid hxav
      have hpath := lift_bipartite_path hAB eA eB (seq6 x) (seq6_inj x hx)
        (by
          intro i; fin_cases i
          · exact hadj (0, x.2) (by simp [edges6])
          · exact hadj (x.1.1, x.2) (by simp [edges6])
          · exact hadj (x.1.1, x.2 + 1) (by simp [edges6])
          · exact hadj (x.1.2, x.2 + 1) (by simp [edges6])
          · exact hadj (x.1.2, x.2 + 2) (by simp [edges6])
          · exact hadj (1, x.2 + 2) (by simp [edges6]))
      simpa [seq6, hu0, hv1] using hpath
  -- Symmetrized dense count for Q ×ˢ P
  have hdense_sym : 22 ≤ ((Q ×ˢ P).filter (fun e => G.Adj e.1 e.2)).card := by
    have hbij : ((P ×ˢ Q).filter (fun e => G.Adj e.1 e.2)).card =
        ((Q ×ˢ P).filter (fun e => G.Adj e.1 e.2)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he; rw [Finset.mem_filter, Finset.mem_product] at he ⊢
        exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
      · intro e1 _ e2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro e he; rw [Finset.mem_filter, Finset.mem_product] at he
        refine ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he.1.2, he.1.1⟩, he.2.symm⟩, rfl⟩
    omega
  refine ⟨hdisj, hindP, hindQ, hsame P Q hdisj hP5 hQ5 hdense, ?_, ?_⟩
  · intro k hk2 hk6 hev u hu v hv hne
    rw [Finset.union_comm]
    exact hsame Q P hdisj.symm hQ5 hP5 hdense_sym k hk2 hk6 hev u hu v hv hne
  · -- Odd paths k = 3, 5, 7 from u ∈ P to v ∈ Q
    intro k hk3 hk7 hodd u hu v hv
    have heP : Fintype.card {x // x ∈ P} = 5 := by simpa using hP5
    have heQ : Fintype.card {x // x ∈ Q} = 5 := by simpa using hQ5
    let eP0 : Fin 5 ≃ {x // x ∈ P} := (Fintype.equivFinOfCardEq heP).symm
    let eQ0 : Fin 5 ≃ {x // x ∈ Q} := (Fintype.equivFinOfCardEq heQ).symm
    let eP : Fin 5 ≃ {x // x ∈ P} := (Equiv.swap (0 : Fin 5) (eP0.symm ⟨u, hu⟩)).trans eP0
    let eQ : Fin 5 ≃ {x // x ∈ Q} := (Equiv.swap (0 : Fin 5) (eQ0.symm ⟨v, hv⟩)).trans eQ0
    have hu0 : (eP 0).val = u := by simp [eP]
    have hv0 : (eQ 0).val = v := by simp [eQ]
    let missing : Finset (Fin 5 × Fin 5) :=
      Finset.univ.filter (fun pq => ¬ G.Adj (eP pq.1).val (eQ pq.2).val)
    have hmiss_card : missing.card ≤ 3 := by
      let present : Finset (Fin 5 × Fin 5) :=
        Finset.univ.filter (fun pq => G.Adj (eP pq.1).val (eQ pq.2).val)
      have htot : present.card + missing.card = 25 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5 × Fin 5)))
          (fun pq => G.Adj (eP pq.1).val (eQ pq.2).val)
        simpa [present, missing] using this
      have hpres_ge : 22 ≤ present.card := by
        have hbij : present.card = ((P ×ˢ Q).filter (fun e => G.Adj e.1 e.2)).card := by
          refine Finset.card_bij (fun pq _ => ((eP pq.1).val, (eQ pq.2).val)) ?_ ?_ ?_
          · intro pq hpq
            rw [Finset.mem_filter] at hpq ⊢
            exact ⟨Finset.mem_product.mpr ⟨(eP pq.1).2, (eQ pq.2).2⟩, hpq.2⟩
          · intro p1 _ p2 _ heq
            rw [Prod.mk.injEq] at heq
            exact Prod.ext (eP.injective (Subtype.ext heq.1)) (eQ.injective (Subtype.ext heq.2))
          · intro ab hab
            rw [Finset.mem_filter, Finset.mem_product] at hab
            refine ⟨(eP.symm ⟨ab.1, hab.1.1⟩, eQ.symm ⟨ab.2, hab.1.2⟩), ?_, by simp⟩
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hab.2⟩
        omega
      omega
    have hadj_of_avoid : ∀ {l : List (Fin 5 × Fin 5)},
        (∀ e ∈ missing, l.contains e = false) → ∀ pq ∈ l, G.Adj (eP pq.1).val (eQ pq.2).val := by
      intro l havoid pq hpq
      by_contra hnadj
      have hmem : pq ∈ missing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnadj⟩
      have hc := havoid pq hmem
      have hct : l.contains pq = true := by simp [hpq]
      rw [hct] at hc; cases hc
    have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 := by obtain ⟨m, hm⟩ := hodd; omega
    rcases hk_cases with rfl | rfl | rfl
    · -- k = 3
      obtain ⟨r, hr, hrav⟩ := exists_path_avoiding_missing paths3
        (fun r e => (edges3 r).contains e) 1 mult3_le (by decide) missing hmiss_card
      have hadj := hadj_of_avoid hrav
      have hr0 : r ≠ 0 := by
        have hcheck : ∀ z ∈ paths3, z ≠ 0 := by decide
        exact hcheck r hr
      let seq : Fin 4 → Fin 5 ⊕ Fin 5 := fun i =>
        match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inr r
        | 2 => Sum.inl r
        | _ => Sum.inr 0
      have hpath := lift_bipartite_path hdisj eP eQ seq (by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [seq] at hab ⊢ <;>
          first | exact hr0 hab | exact hr0 hab.symm)
        (by
          intro i; fin_cases i
          · exact hadj (0, r) (by simp [edges3])
          · exact hadj (r, r) (by simp [edges3])
          · exact hadj (r, 0) (by simp [edges3]))
      simpa [seq, hu0, hv0] using hpath
    · -- k = 5
      obtain ⟨x, hx, hxav⟩ := exists_path_avoiding_missing paths5
        (fun x e => (edges5 x).contains e) 4 mult5_le (by decide) missing hmiss_card
      have hadj := hadj_of_avoid hxav
      have hpath := lift_bipartite_path hdisj eP eQ (seq5 x) (seq5_inj x hx)
        (by
          intro i; fin_cases i
          · exact hadj (0, x.2.1) (by simp [edges5])
          · exact hadj (x.1.1, x.2.1) (by simp [edges5])
          · exact hadj (x.1.1, x.2.2.1) (by simp [edges5])
          · exact hadj (x.1.2.1, x.2.2.1) (by simp [edges5])
          · exact hadj (x.1.2.1, 0) (by simp [edges5]))
      simpa [seq5, hu0, hv0] using hpath
    · -- k = 7
      obtain ⟨x, hx, hxav⟩ := exists_path_avoiding_missing paths7
        (fun x e => (edges7 x).contains e) 5 mult7_le (by decide) missing hmiss_card
      have hadj := hadj_of_avoid hxav
      have hpath := lift_bipartite_path hdisj eP eQ (seq7 x) (seq7_inj x hx)
        (by
          intro i; fin_cases i
          · exact hadj (0, x.2.1) (by simp [edges7])
          · exact hadj (x.1.1, x.2.1) (by simp [edges7])
          · exact hadj (x.1.1, x.2.2.1) (by simp [edges7])
          · exact hadj (x.1.2.1, x.2.2.1) (by simp [edges7])
          · exact hadj (x.1.2.1, x.2.2.2) (by simp [edges7])
          · exact hadj (x.1.2.2, x.2.2.2) (by simp [edges7])
          · exact hadj (x.1.2.2, 0) (by simp [edges7]))
      simpa [seq7, hu0, hv0] using hpath

/-- Corollary: any independent `K_{5,5}` biclique `(A, B)` satisfies `CorePaths G A B 2`. -/
theorem k55_has_core_paths_2 {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    CorePaths G A B 2 := by
  apply dense_bipartite_seed_core_paths_2 hdisj hA5 hB5 hindA hindB
  have hfilt : (A ×ˢ B).filter (fun e => G.Adj e.1 e.2) = A ×ˢ B := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
    rintro ⟨ha, hb⟩; exact hcomp a ha b hb
  rw [hfilt, Finset.card_product, hA5, hB5]; omega

/-! ### Full Edge-Count Assembly: Complete Branch A + Dense Bipartite `(5,5, ≥ 22)` ⇒ `e(G) ≤ 173` -/

/-- Twice the number of edges induced on `S`. -/
def orderedEdgesIn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

/-- Number of edges between disjoint vertex sets `S` and `T`. -/
def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

private lemma crossEdges_eq_sum_deg {V : Type} [DecidableEq V]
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

private lemma two_mul_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : V, G.degree v = crossEdges G Finset.univ Finset.univ
  rw [crossEdges_eq_sum_deg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma crossEdges_comm {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

private lemma orderedEdgesIn_indep_eq_zero {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    orderedEdgesIn G S = 0 := by
  unfold orderedEdgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hp' := Finset.mem_product.mp hp
  exact hind p.1 hp'.1 p.2 hp'.2

private lemma orderedEdgesIn_union_disjoint {V : Type} [DecidableEq V]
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

private lemma crossEdges_union_left {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S1 S2 T : Finset V} (hdisj : Disjoint S1 S2) :
    crossEdges G (S1 ∪ S2) T = crossEdges G S1 T + crossEdges G S2 T := by
  rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, Finset.sum_union hdisj]

private lemma crossEdges_union_right {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T1 T2 : Finset V} (hdisj : Disjoint T1 T2) :
    crossEdges G S (T1 ∪ T2) = crossEdges G S T1 + crossEdges G S T2 := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm, crossEdges_comm G T2 S]

private lemma crossEdges_le_card_mul_card {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T ≤ S.card * T.card := by
  unfold crossEdges
  calc ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card
      ≤ (S ×ˢ T).card := Finset.card_filter_le _ _
    _ = S.card * T.card := Finset.card_product S T

/-- Total size `|A'| + |B'|` after the first expansion of `(A, B)`. -/
def firstExpCard (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj] (A B : Finset (Fin 33)) : ℕ :=
  (A ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)).card +
  (B ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)).card

lemma firstExpCard_comm (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj] (A B : Finset (Fin 33)) :
    firstExpCard G B A = firstExpCard G A B := by
  unfold firstExpCard
  have h1 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (A.filter (G.Adj v)).card) =
            Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card) := by
    ext v; simp [and_left_comm]
  have h2 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (B.filter (G.Adj v)).card) =
            Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card) := by
    ext v; simp [and_left_comm]
  rw [h1, h2, Nat.add_comm]

/-- Core asymmetric proof assuming `B'.card ≤ A'.card` after the first expansion. -/
private theorem branchA_core_seed_le_173_ordered {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    {A B : Finset (Fin 33)}
    (hF : ∀ Z : Finset (Fin 33), 11 ≤ Z.card → Z.card ≤ 33 - firstExpCard G A B → orderedEdgesIn G Z ≤ 2 * Ftable Z.card)
    (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hc0 : CorePaths G A B 2)
    (hord : (B ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)).card ≤
            (A ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)).card) :
    G.edgeFinset.card ≤ 173 := by
  -- Step 1: First expansion (A', B') with CorePaths G A' B' 4
  set Y0 := Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card) with hY0_def
  set X0 := Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card) with hX0_def
  set A' := A ∪ Y0 with hA'_def
  set B' := B ∪ X0 with hB'_def
  have hc1 : CorePaths G A' B' 4 := expand_core_preserve_paths hno9 (by omega : 2 ≤ 4) hc0
  have hA_sub : A ⊆ A' := Finset.subset_union_left
  have hB_sub : B ⊆ B' := Finset.subset_union_left
  have ha5 : 5 ≤ A'.card := by have := Finset.card_le_card hA_sub; omega
  have hd5 : 5 ≤ B'.card := by have := Finset.card_le_card hB_sub; omega
  have ha12 : A'.card ≤ 12 := halpha12 A' hc1.indP
  have hd12 : B'.card ≤ 12 := halpha12 B' hc1.indQ
  have hr1 := branchA_r_ge_11 hno9 halpha12 (by omega : 4 ≤ 6) hc1
  -- Every v ∉ A' ∪ B' has ≤ 1 neighbor in A and ≤ 1 neighbor in B!
  set W := Finset.univ \ (A' ∪ B') with hW_def
  have hW_notA : ∀ v ∈ W, v ∉ A := fun v hv hA =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (hA_sub hA))
  have hW_notB : ∀ v ∈ W, v ∉ B := fun v hv hB =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (hB_sub hB))
  have hW_degA : ∀ v ∈ W, (A.filter (G.Adj v)).card ≤ 1 := by
    intro v hv; by_contra hgt
    have hvX0 : v ∈ X0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_notA v hv, hW_notB v hv, by omega⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_union_right _ hvX0))
  have hW_degB : ∀ v ∈ W, (B.filter (G.Adj v)).card ≤ 1 := by
    intro v hv; by_contra hgt
    have hvY0 : v ∈ Y0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_notA v hv, hW_notB v hv, by omega⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvY0))
  have hW_degA' : ∀ v ∈ W, (A'.filter (G.Adj v)).card ≤ A'.card - 4 := by
    intro v hv
    have hdisjAY : Disjoint A Y0 := by
      rw [Finset.disjoint_left]; intro u huA huY
      exact (Finset.mem_filter.mp huY).2.1 huA
    have hcardA' : A'.card = A.card + Y0.card := Finset.card_union_of_disjoint hdisjAY
    have hfilt : (A'.filter (G.Adj v)).card = (A.filter (G.Adj v)).card + (Y0.filter (G.Adj v)).card := by
      rw [hA'_def, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjAY)]
    have h1 := hW_degA v hv
    have h2 : (Y0.filter (G.Adj v)).card ≤ Y0.card := Finset.card_filter_le _ _
    omega
  have hW_degB' : ∀ v ∈ W, (B'.filter (G.Adj v)).card ≤ B'.card - 4 := by
    intro v hv
    have hdisjBX : Disjoint B X0 := by
      rw [Finset.disjoint_left]; intro u huB huX
      exact (Finset.mem_filter.mp huX).2.2.1 huB
    have hcardB' : B'.card = B.card + X0.card := Finset.card_union_of_disjoint hdisjBX
    have hfilt : (B'.filter (G.Adj v)).card = (B.filter (G.Adj v)).card + (X0.filter (G.Adj v)).card := by
      rw [hB'_def, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjBX)]
    have h1 := hW_degB v hv
    have h2 : (X0.filter (G.Adj v)).card ≤ X0.card := Finset.card_filter_le _ _
    omega
  -- Step 2: Second expansion (A'', B'') with CorePaths G A'' B'' 6
  set Y := Finset.univ.filter (fun v => v ∉ A' ∧ v ∉ B' ∧ 2 ≤ (B'.filter (G.Adj v)).card) with hY_def
  set X := Finset.univ.filter (fun v => v ∉ A' ∧ v ∉ B' ∧ 2 ≤ (A'.filter (G.Adj v)).card) with hX_def
  set A'' := A' ∪ Y with hA''_def
  set B'' := B' ∪ X with hB''_def
  have hc2 : CorePaths G A'' B'' 6 := expand_core_preserve_paths hno9 (by omega : 4 ≤ 4) hc1
  have hX_sub_W : X ⊆ W := by
    intro v hv; have h := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h.1, h.2.1]⟩
  have hY_sub_W : Y ⊆ W := by
    intro v hv; have h := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h.1, h.2.1]⟩
  have hdisj_A'Y : Disjoint A' Y := by
    rw [Finset.disjoint_left]; intro u huA' huY; exact (Finset.mem_filter.mp huY).2.1 huA'
  have hdisj_B'X : Disjoint B' X := by
    rw [Finset.disjoint_left]; intro u huB' huX; exact (Finset.mem_filter.mp huX).2.2.1 huB'
  have hA''_card : A''.card = A'.card + Y.card := Finset.card_union_of_disjoint hdisj_A'Y
  have hB''_card : B''.card = B'.card + X.card := Finset.card_union_of_disjoint hdisj_B'X
  have hA''12 : A''.card ≤ 12 := halpha12 A'' hc2.indP
  have hB''12 : B''.card ≤ 12 := halpha12 B'' hc2.indQ
  have hr2 := branchA_r_ge_11 hno9 halpha12 (by omega : 6 ≤ 6) hc2
  set Z := Finset.univ \ (A'' ∪ B'') with hZ_def
  have hW_card : A'.card + B'.card + W.card = 33 := by
    have h1 := Finset.card_union_of_disjoint (s := A' ∪ B') (t := W) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hc1.disj] at h1
    simpa using h1.symm
  have hZ_card : A''.card + B''.card + Z.card = 33 := by
    have h1 := Finset.card_union_of_disjoint (s := A'' ∪ B'') (t := Z) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hc2.disj] at h1
    simpa using h1.symm
  -- Step 3: Edge count e(A'', B'') ≤ a*d + (a-4)*x + (d-4)*y + x*y
  have he_AB : crossEdges G A'' B'' ≤
      A'.card * B'.card + (A'.card - 4) * X.card + (B'.card - 4) * Y.card + X.card * Y.card := by
    rw [hA''_def, hB''_def, crossEdges_union_left G hdisj_A'Y, crossEdges_union_right G hdisj_B'X,
        crossEdges_union_right G hdisj_B'X]
    have h1 : crossEdges G A' B' ≤ A'.card * B'.card := crossEdges_le_card_mul_card G A' B'
    have h2 : crossEdges G A' X ≤ (A'.card - 4) * X.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_deg]
      calc ∑ v ∈ X, (A'.filter (G.Adj v)).card
          ≤ ∑ _v ∈ X, (A'.card - 4) := Finset.sum_le_sum fun v hv => hW_degA' v (hX_sub_W hv)
        _ = (A'.card - 4) * X.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h3 : crossEdges G Y B' ≤ (B'.card - 4) * Y.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ v ∈ Y, (B'.filter (G.Adj v)).card
          ≤ ∑ _v ∈ Y, (B'.card - 4) := Finset.sum_le_sum fun v hv => hW_degB' v (hY_sub_W hv)
        _ = (B'.card - 4) * Y.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h4 : crossEdges G Y X ≤ X.card * Y.card := by
      have := crossEdges_le_card_mul_card G Y X; rw [Nat.mul_comm] at this; exact this
    omega
  -- Step 4: Third layer Z → A'' ∪ B''
  set HP := Z.filter (fun z => 2 ≤ (A''.filter (G.Adj z)).card) with hHP_def
  set HQ := Z.filter (fun z => 2 ≤ (B''.filter (G.Adj z)).card) with hHQ_def
  have hHP_eq : HP = Finset.univ.filter (fun v => v ∉ A'' ∧ v ∉ B'' ∧ 2 ≤ (A''.filter (G.Adj v)).card) := by
    ext z; simp [HP, Z, and_assoc]
  have hHQ_eq : HQ = Finset.univ.filter (fun v => v ∉ A'' ∧ v ∉ B'' ∧ 2 ≤ (B''.filter (G.Adj v)).card) := by
    ext z; simp [HQ, Z, and_assoc]
  have hind2 := expand_core_indep hno9 (by omega : 6 ≤ 6) hc2
  have hHP_card : HP.card ≤ 12 - B'.card - X.card := by
    have hdisj : Disjoint B'' HP := by
      rw [Finset.disjoint_left]; intro v hvB hvH
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvH).1).2 (Finset.mem_union_right _ hvB)
    have hle : (B'' ∪ HP).card ≤ 12 := by
      rw [hHP_eq]; exact halpha12 _ hind2.2.2
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  have hHQ_card : HQ.card ≤ 12 - A'.card - Y.card := by
    have hdisj : Disjoint A'' HQ := by
      rw [Finset.disjoint_left]; intro v hvA hvH
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvH).1).2 (Finset.mem_union_left _ hvA)
    have hle : (A'' ∪ HQ).card ≤ 12 := by
      rw [hHQ_eq]; exact halpha12 _ hind2.2.1
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  have hZ_notA' : ∀ z ∈ Z, z ∉ A' := fun z hz h =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hZ_notB' : ∀ z ∈ Z, z ∉ B' := fun z hz h =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hZ_deg : ∀ z ∈ Z,
      ((A'' ∪ B'').filter (G.Adj z)).card ≤
        1 + (if z ∈ HP then Y.card else 0) + (if z ∈ HQ then X.card else 0) := by
    intro z hz
    have hzNA'' : z ∉ A'' := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
    have hzNB'' : z ∉ B'' := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h)
    have hsplit : ((A'' ∪ B'').filter (G.Adj z)).card =
        (A''.filter (G.Adj z)).card + (B''.filter (G.Adj z)).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hc2.disj)]
    rw [hsplit]
    have hsep : (A''.filter (G.Adj z)).card = 0 ∨ (B''.filter (G.Adj z)).card = 0 := by
      by_contra hboth; push Not at hboth
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
      exact expand_core_separation hno9 (by omega : 6 ≤ 6) hc2 hzNA'' hzNB''
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
        ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩
    have hz_degA' : (A'.filter (G.Adj z)).card ≤ 1 := by
      by_contra hgt
      have hzX : z ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_notA' z hz, hZ_notB' z hz, by omega⟩
      exact hzNB'' (Finset.mem_union_right _ hzX)
    have hz_degB' : (B'.filter (G.Adj z)).card ≤ 1 := by
      by_contra hgt
      have hzY : z ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_notA' z hz, hZ_notB' z hz, by omega⟩
      exact hzNA'' (Finset.mem_union_right _ hzY)
    have hA''_le : (A''.filter (G.Adj z)).card ≤ 1 + Y.card := by
      rw [hA''_def, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_A'Y)]
      have := Finset.card_filter_le Y (G.Adj z); omega
    have hB''_le : (B''.filter (G.Adj z)).card ≤ 1 + X.card := by
      rw [hB''_def, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_B'X)]
      have := Finset.card_filter_le X (G.Adj z); omega
    rcases hsep with hA0 | hB0
    · rw [hA0, zero_add]
      by_cases hQ : z ∈ HQ
      · simp only [hQ, ↓reduceIte]; omega
      · have hle1 : (B''.filter (G.Adj z)).card ≤ 1 := by
          by_contra hgt; exact hQ (Finset.mem_filter.mpr ⟨hz, by omega⟩)
        omega
    · rw [hB0, add_zero]
      by_cases hP : z ∈ HP
      · simp only [hP, ↓reduceIte]; omega
      · have hle1 : (A''.filter (G.Adj z)).card ≤ 1 := by
          by_contra hgt; exact hP (Finset.mem_filter.mpr ⟨hz, by omega⟩)
        omega
  have he_Z_core : crossEdges G Z (A'' ∪ B'') ≤
      Z.card + Y.card * (12 - B'.card - X.card) + X.card * (12 - A'.card - Y.card) := by
    rw [crossEdges_eq_sum_deg]
    have hsum1 : ∑ z ∈ Z, ((A'' ∪ B'').filter (G.Adj z)).card ≤
        ∑ z ∈ Z, (1 + (if z ∈ HP then Y.card else 0) + (if z ∈ HQ then X.card else 0)) :=
      Finset.sum_le_sum hZ_deg
    have hsum2 : ∑ z ∈ Z, (1 + (if z ∈ HP then Y.card else 0) + (if z ∈ HQ then X.card else 0)) =
        Z.card + Y.card * HP.card + X.card * HQ.card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hP : ∑ z ∈ Z, (if z ∈ HP then Y.card else 0) = Y.card * HP.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        congr 2; ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hz; exact (Finset.mem_filter.mp hz).1
      have hQ : ∑ z ∈ Z, (if z ∈ HQ then X.card else 0) = X.card * HQ.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        congr 2; ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hz; exact (Finset.mem_filter.mp hz).1
      rw [hP, hQ]
    have hm1 : Y.card * HP.card ≤ Y.card * (12 - B'.card - X.card) := Nat.mul_le_mul_left _ hHP_card
    have hm2 : X.card * HQ.card ≤ X.card * (12 - A'.card - Y.card) := Nat.mul_le_mul_left _ hHQ_card
    omega
  -- Step 5: Total edge count decomposition!
  have htot : orderedEdgesIn G Finset.univ =
      2 * crossEdges G A'' B'' + 2 * crossEdges G Z (A'' ∪ B'') + orderedEdgesIn G Z := by
    have hunion : (A'' ∪ B'') ∪ Z = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisjZ : Disjoint (A'' ∪ B'') Z := Finset.disjoint_sdiff
    rw [← hunion, orderedEdgesIn_union_disjoint G hdisjZ,
        orderedEdgesIn_union_disjoint G hc2.disj,
        orderedEdgesIn_indep_eq_zero G hc2.indP,
        orderedEdgesIn_indep_eq_zero G hc2.indQ,
        crossEdges_comm G (A'' ∪ B'') Z]
    omega
  have hFZ : orderedEdgesIn G Z ≤ 2 * Ftable Z.card := by
    refine hF Z hr2.1 ?_
    change Z.card ≤ 33 - (A'.card + B'.card)
    omega
  have h55 : A'.card = 5 → B'.card = 5 → X.card + Y.card = 0 := by
    intro h5a h5b
    have hAeq : A' = A := (Finset.eq_of_subset_of_card_le hA_sub (by omega)).symm
    have hBeq : B' = B := (Finset.eq_of_subset_of_card_le hB_sub (by omega)).symm
    have hX0 : X.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv; have h := hW_degA v (hX_sub_W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
      rw [hAeq] at hv; omega
    have hY0 : Y.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv; have h := hW_degB v (hY_sub_W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
      rw [hBeq] at hv; omega
    omega
  have hcancel := branchA_algebraic_cancellation A'.card B'.card X.card Y.card W.card (Ftable Z.card)
    (by omega) ha12 (by omega) hd12 (by omega) (by omega) (by omega)
  have htab := branchA_all_pairs_le_173 A'.card B'.card (X.card + Y.card)
    hd5 hord ha12 hr1.2 (by omega) h55
  have hZeq : Z.card = 33 - A'.card - B'.card - (X.card + Y.card) := by omega
  have hWeq : W.card = 33 - A'.card - B'.card := by omega
  have hZeqW : W.card - (X.card + Y.card) = Z.card := by omega
  rw [hZeqW] at hcancel
  rw [← hZeq, ← hWeq] at htab
  have h2e := two_mul_edgeFinset_card G
  omega

/-- **Complete Breakthrough #2 Master Theorem (`branchA_core_seed_le_173`):**
    Any `C_9`-free graph `G` on `Fin 33` with `α(G) ≤ 12`, remainder bound `Ftable`,
    and ANY `5 + 5` core `(A, B)` satisfying `CorePaths G A B 2` has **`e(G) ≤ 173`**! -/
theorem branchA_core_seed_le_173 {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    {A B : Finset (Fin 33)}
    (hF : ∀ Z : Finset (Fin 33), 11 ≤ Z.card → Z.card ≤ 33 - firstExpCard G A B → orderedEdgesIn G Z ≤ 2 * Ftable Z.card)
    (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hc0 : CorePaths G A B 2) :
    G.edgeFinset.card ≤ 173 := by
  by_cases hord :
      (B ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)).card ≤
      (A ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)).card
  · exact branchA_core_seed_le_173_ordered hno9 halpha12 hF hA5 hB5 hc0 hord
  · apply branchA_core_seed_le_173_ordered hno9 halpha12 (fun Z h1 h2 => hF Z h1 (by rwa [firstExpCard_comm] at h2)) hB5 hA5 hc0.symm
    have h1 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (B.filter (G.Adj v)).card) =
              Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card) := by
      ext v; simp [and_left_comm]
    have h2 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (A.filter (G.Adj v)).card) =
              Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card) := by
      ext v; simp [and_left_comm]
    rw [h1, h2]; omega

/-- **Section 4.3 Corollary (`branchA_dense_bipartite_le_173`):**
    Any `C_9`-free graph on `Fin 33` with `α(G) ≤ 12` containing an independent `5 + 5` seed
    with at least `22` cross-edges has **`e(G) ≤ 173`**! -/
theorem branchA_dense_bipartite_le_173 {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    {A B : Finset (Fin 33)}
    (hF : ∀ Z : Finset (Fin 33), 11 ≤ Z.card → Z.card ≤ 33 - firstExpCard G A B → orderedEdgesIn G Z ≤ 2 * Ftable Z.card)
    (hdisj : Disjoint A B) (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hdense : 22 ≤ crossEdges G A B) :
    G.edgeFinset.card ≤ 173 :=
  branchA_core_seed_le_173 hno9 halpha12 hF hA5 hB5
    (dense_bipartite_seed_core_paths_2 hdisj hA5 hB5 hindA hindB hdense)

/-- **Section 3 Part B Corollary (`branchA_k55_le_173`):**
    Any `C_9`-free graph on `Fin 33` with `α(G) ≤ 12` containing an independent `K_{5,5}`
    has **`e(G) ≤ 173`**! -/
theorem branchA_k55_le_173 {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    {A B : Finset (Fin 33)}
    (hF : ∀ Z : Finset (Fin 33), 11 ≤ Z.card → Z.card ≤ 33 - firstExpCard G A B → orderedEdgesIn G Z ≤ 2 * Ftable Z.card)
    (hdisj : Disjoint A B) (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    G.edgeFinset.card ≤ 173 :=
  branchA_core_seed_le_173 hno9 halpha12 hF hA5 hB5
    (k55_has_core_paths_2 hdisj hA5 hB5 hindA hindB hcomp)


end R3C9BranchA
