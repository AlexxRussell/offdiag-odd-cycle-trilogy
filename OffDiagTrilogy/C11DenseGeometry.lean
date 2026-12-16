module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

/-!
# The three expansions of a dense seed

A length-nine path rules out a vertex adjacent to both sides. A length-eight
path rules out an edge between two vertices joining the same side. The
lower endpoint of each range increases by two at each expansion.
-/

open SimpleGraph
namespace C11Extremal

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

/-- Close a 9-edge path in `S` between `u, v` with an external vertex `w ∉ S` into a `C_11`. -/
lemma cycle11_of_ext1_path9 {V : Type} {G : SimpleGraph V} {S : Finset V} {w u v : V}
    (hw : w ∉ S) (hwu : G.Adj w u) (hwv : G.Adj w v) (hp : HasSimplePathIn G S 9 u v) :
    cycleGraph 11 ⊑ G := by
  obtain ⟨f, hinj, hmem, h0, h9, hadj⟩ := hp
  let g : Fin 11 → V := fun i =>
    if h : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
  apply copyEleven g
  · intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ hmem _) hw
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ hmem _) hw
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · intro i
    by_cases hi0 : i.val = 0
    · have hi1 : (i + 1 : Fin 11).val = 1 := by
        have h : i = 0 := Fin.ext hi0; subst h; decide
      have hne1 : ¬ ((i + 1 : Fin 11).val = 0) := by omega
      simp only [g, hi0, hne1, ↓reduceDIte]
      have : (⟨(i + 1 : Fin 11).val - 1, by omega⟩ : Fin 10) = 0 := Fin.ext (by dsimp; omega)
      rw [this, h0]; exact hwu
    · by_cases hi10 : i.val = 10
      · have hi1 : (i + 1 : Fin 11).val = 0 := by
          have h : i = 10 := Fin.ext hi10; subst h; decide
        simp only [g, hi0, hi1, ↓reduceDIte]
        have : (⟨i.val - 1, by omega⟩ : Fin 10) = ⟨9, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, h9]; exact hwv.symm
      · have hi1 : (i + 1 : Fin 11).val = i.val + 1 := by
          change (i.val + 1) % 11 = i.val + 1; exact Nat.mod_eq_of_lt (by omega)
        have hne1 : ¬ ((i + 1 : Fin 11).val = 0) := by omega
        simp only [g, hi0, hne1, ↓reduceDIte]
        have h2 : (⟨(i + 1 : Fin 11).val - 1, by omega⟩ : Fin 10) = ⟨(i.val - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2]; exact hadj ⟨i.val - 1, by omega⟩


/-- Close the path using two adjacent exterior vertices. -/
lemma cycle11_of_ext2_path8 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {x y u v : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : G.Adj x y) (hxu : G.Adj x u) (hyv : G.Adj y v)
    (hp : HasSimplePathIn G S 8 u v) :
    cycleGraph 11 ⊑ G :=
  cycle11_of_ext1_path9 (by simp [hy, hxy.ne.symm] : y ∉ insert x S)
    hxy.symm hyv (hasSimplePathIn_cons hx hxu hp)

/-! ### Section 3.1: Path-Preserving Expansion Lemma -/

/-- A bipartite core `(P, Q)` with guaranteed simple paths inside `P ∪ Q` of all even lengths
    in `[L, 8]` (same side) and odd lengths in `[L + 1, 9]` (opposite sides). -/
structure CorePaths {V : Type} [DecidableEq V] (G : SimpleGraph V) (P Q : Finset V) (L : ℕ) : Prop where
  disj : Disjoint P Q
  indP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v
  indQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v
  sameP : ∀ k : ℕ, L ≤ k → k ≤ 8 → Even k → ∀ u ∈ P, ∀ v ∈ P, u ≠ v → HasSimplePathIn G (P ∪ Q) k u v
  sameQ : ∀ k : ℕ, L ≤ k → k ≤ 8 → Even k → ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → HasSimplePathIn G (P ∪ Q) k u v
  opp : ∀ k : ℕ, L + 1 ≤ k → k ≤ 9 → Odd k → ∀ u ∈ P, ∀ v ∈ Q, HasSimplePathIn G (P ∪ Q) k u v

/-- **Separation (Sec. 3.1):** If `L ≤ 8` (so length-9 opposite-side paths exist),
    no vertex outside `P ∪ Q` can touch both `P` and `Q`. -/
theorem expand_core_separation {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hno11 : ¬ (cycleGraph 11 ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 8)
    (hc : CorePaths G P Q L) {w : V} (hwP : w ∉ P) (hwQ : w ∉ Q)
    {p q : V} (hp : p ∈ P) (hq : q ∈ Q) :
    ¬ (G.Adj w p ∧ G.Adj w q) := by
  rintro ⟨hwp, hwq⟩
  have hwPQ : w ∉ P ∪ Q := by simp [hwP, hwQ]
  exact hno11 (cycle11_of_ext1_path9 hwPQ hwp hwq (hc.opp 9 (by omega) le_rfl (by decide) p hp q hq))

/-- **Independence (Sec. 3.1):** If `L ≤ 8` (so length-8 same-side paths exist),
    `X = {v ∉ P ∪ Q | d_P(v) ≥ 2}` and `Y = {v ∉ P ∪ Q | d_Q(v) ≥ 2}` are independent,
    disjoint, and `P⁺ = P ∪ Y`, `Q⁺ = Q ∪ X` are disjoint independent sets. -/
theorem expand_core_indep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno11 : ¬ (cycleGraph 11 ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 8) (hc : CorePaths G P Q L) :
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
    exact hno11 (cycle11_of_ext2_path8 (by simp [hx₁m.1, hx₁m.2.1]) (by simp [hx₂m.1, hx₂m.2.1])
      h12 hxp₁ hxp₂ (hc.sameP 8 hL le_rfl (by decide) p₁ hp₁ p₂ hp₂ hp₂ne.symm))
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
    exact hno11 (cycle11_of_ext2_path8 (by simp [hy₁m.1, hy₁m.2.1]) (by simp [hy₂m.1, hy₂m.2.1])
      h12 hyq₁ hyq₂ (hc.sameQ 8 hL le_rfl (by decide) q₁ hq₁ q₂ hq₂ hq₂ne.symm))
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
        exact expand_core_separation hno11 hL hc hYm.1 hYm.2.1
          (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
          ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huP | huY <;> rcases Finset.mem_union.mp hv with hvP | hvY
    · exact hc.indP u huP v hvP huv
    · have hYm := (Finset.mem_filter.mp hvY).2
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (G.Adj v)).card)
      exact expand_core_separation hno11 hL hc hYm.1 hYm.2.1 huP (Finset.mem_filter.mp hq).1
        ⟨huv.symm, (Finset.mem_filter.mp hq).2⟩
    · have hYm := (Finset.mem_filter.mp huY).2
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q.filter (G.Adj u)).card)
      exact expand_core_separation hno11 hL hc hYm.1 hYm.2.1 hvP (Finset.mem_filter.mp hq).1
        ⟨huv, (Finset.mem_filter.mp hq).2⟩
    · exact hYind u huY v hvY huv
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huQ | huX <;> rcases Finset.mem_union.mp hv with hvQ | hvX
    · exact hc.indQ u huQ v hvQ huv
    · have hXm := (Finset.mem_filter.mp hvX).2
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (G.Adj v)).card)
      exact expand_core_separation hno11 hL hc hXm.1 hXm.2.1 (Finset.mem_filter.mp hp).1 huQ
        ⟨(Finset.mem_filter.mp hp).2, huv.symm⟩
    · have hXm := (Finset.mem_filter.mp huX).2
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (G.Adj u)).card)
      exact expand_core_separation hno11 hL hc hXm.1 hXm.2.1 (Finset.mem_filter.mp hp).1 hvQ
        ⟨(Finset.mem_filter.mp hp).2, huv⟩
    · exact hXind u huX v hvX huv

/-- **Preservation of Paths (Sec. 3.1):** Expanding `(P, Q)` with `CorePaths G P Q L` (`L ≤ 6`)
    yields `CorePaths G (P ∪ Y) (Q ∪ X) (L + 2)`. -/
theorem expand_core_preserve_paths {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno11 : ¬ (cycleGraph 11 ⊑ G)) {P Q : Finset V} {L : ℕ} (hL : L ≤ 6) (hc : CorePaths G P Q L) :
    let X := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (P.filter (G.Adj v)).card)
    let Y := Finset.univ.filter (fun v : V => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (Q.filter (G.Adj v)).card)
    CorePaths G (P ∪ Y) (Q ∪ X) (L + 2) := by
  intro X Y
  obtain ⟨hdisj', hindP', hindQ'⟩ := expand_core_indep hno11 (by omega) hc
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
  · -- sameP: even k ∈ [L+2, 8]
    intro k hkL hk8 hkeven u hu v hv huv
    have hodd1 : Odd (k - 1) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have heven2 : Even (k - 2) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rcases Finset.mem_union.mp hu with huP | huY <;> rcases Finset.mem_union.mp hv with hvP | hvY
    · exact hasSimplePathIn_mono hsubPQ (hc.sameP k (by omega) hk8 hkeven u huP v hvP huv)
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
  · -- sameQ: even k ∈ [L+2, 8]
    intro k hkL hk8 hkeven u hu v hv huv
    have hodd1 : Odd (k - 1) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have heven2 : Even (k - 2) := by rcases hkeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rcases Finset.mem_union.mp hu with huQ | huX <;> rcases Finset.mem_union.mp hv with hvQ | hvX
    · exact hasSimplePathIn_mono hsubPQ (hc.sameQ k (by omega) hk8 hkeven u huQ v hvQ huv)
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
  · -- opp: odd k ∈ [L+3, 9]
    intro k hkL hk9 hkodd u hu v hv
    have heven1 : Even (k - 1) := by rcases hkodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hodd2 : Odd (k - 2) := by rcases hkodd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj' hu (h ▸ hv)
    rcases Finset.mem_union.mp hu with huP | huY <;> rcases Finset.mem_union.mp hv with hvQ | hvX
    · exact hasSimplePathIn_mono hsubPQ (hc.opp k (by omega) hk9 hkodd u huP v hvQ)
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


/-! ### At least thirteen vertices remain after expansion. -/

/-- A `12`-vertex graph with `α(H) ≤ 1` is a complete graph `K_{12}`, hence contains `C_11`. -/
lemma cycle11_of_card12_alpha_le_1 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {Z : Finset V} (hZ12 : Z.card = 12)
    (halpha : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.Adj u v) :
    cycleGraph 11 ⊑ G := by
  have heq : Fintype.card {x // x ∈ Z} = 12 := by simpa using hZ12
  let e : Fin 12 ≃ {x // x ∈ Z} := (Fintype.equivFinOfCardEq heq).symm
  let f : Fin 11 → V := fun i => (e ⟨i.val, by omega⟩).val
  apply copyEleven f
  · intro a b hab
    have := congrArg Fin.val (e.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext this
  · intro i
    apply halpha _ (e _).2 _ (e _).2
    intro h
    have h1 := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at h1
    have hne : ∀ j : Fin 11, j.val ≠ (j + 1 : Fin 11).val := by decide
    exact hne i h1

/-- Splitting the independent vertices of the remainder by attachment gives
an independence bound of its order minus eleven. Orders eleven and twelve
would then force a contradiction. -/
theorem branchA_r_ge_13 {G : SimpleGraph (Fin 41)} [DecidableRel G.Adj]
    (hno11 : ¬ (cycleGraph 11 ⊑ G))
    (halpha15 : ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15)
    {P Q : Finset (Fin 41)} {L : ℕ} (hL : L ≤ 8) (hc : CorePaths G P Q L) :
    13 ≤ (Finset.univ \ (P ∪ Q)).card ∧ P.card + Q.card ≤ 28 := by
  let Z := Finset.univ \ (P ∪ Q)
  have hP15 : P.card ≤ 15 := halpha15 P hc.indP
  have hQ15 : Q.card ≤ 15 := halpha15 Q hc.indQ
  have hsum : P.card + Q.card + Z.card = 41 := by
    have h1 := Finset.card_union_of_disjoint (s := P ∪ Q) (t := Z) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hc.disj] at h1
    simpa using h1.symm
  -- Partition Z into Z_P (anticomplete to P) and Z_Q (anticomplete to Q) using Separation.
  let ZP := Z.filter (fun z => ∀ p ∈ P, ¬ G.Adj z p)
  let ZQ := Z.filter (fun z => ∃ p ∈ P, G.Adj z p)
  have hZQ_antiQ : ∀ z ∈ ZQ, ∀ q ∈ Q, ¬ G.Adj z q := by
    intro z hz q hq hzq
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
    obtain ⟨p, hpP, hzp⟩ := (Finset.mem_filter.mp hz).2
    have hzNP : z ∉ P := fun h => (Finset.mem_sdiff.mp hzZ).2 (Finset.mem_union_left _ h)
    have hzNQ : z ∉ Q := fun h => (Finset.mem_sdiff.mp hzZ).2 (Finset.mem_union_right _ h)
    exact expand_core_separation hno11 hL hc hzNP hzNQ hpP hq ⟨hzp, hzq⟩
  -- For any independent set I ⊆ Z, I.card ≤ (15 - P.card) + (15 - Q.card) = Z.card - 11.
  have halphaZ : ∀ I : Finset (Fin 41), I ⊆ Z → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      I.card + 11 ≤ Z.card := by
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
    have hP_IP : P.card + IP.card ≤ 15 := by
      rw [← Finset.card_union_of_disjoint hIP_disj]; exact halpha15 _ hIP_ind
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
    have hQ_IQ : Q.card + IQ.card ≤ 15 := by
      rw [← Finset.card_union_of_disjoint hIQ_disj]; exact halpha15 _ hIQ_ind
    omega
  have hge13 : 13 ≤ Z.card := by
    by_contra hlt13
    have h1112 : Z.card = 11 ∨ Z.card = 12 := by omega
    rcases h1112 with h11 | h12
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
      have h1 := halphaZ {z} (Finset.singleton_subset_iff.mpr hz)
        (fun u hu v hv huv => by
          rw [Finset.mem_singleton] at hu hv; subst hu hv; exact G.loopless.irrefl _ huv)
      simp at h1; omega
    · apply hno11
      apply cycle11_of_card12_alpha_le_1 h12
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
  exact ⟨hge13, by omega⟩

/-- Cancellation in the edge count, with the mixed term on the left. -/
theorem branchA_algebraic_cancellation (a d x y w F : ℕ)
    (ha : 5 ≤ a) (ha15 : a ≤ 15) (hd : 5 ≤ d) (hd15 : d ≤ 15)
    (hx : x ≤ 15 - d) (hy : y ≤ 15 - a) (ht : x + y ≤ w) :
    a * d + (a - 5) * x + (d - 5) * y + x * y + (w - (x + y)) +
      y * (15 - d - x) + x * (15 - a - y) + F + x * y ≤
    a * d + w + 9 * (x + y) + F := by
  have hz1 : ((15 - d - x : ℕ) : ℤ) = 15 - (d : ℤ) - (x : ℤ) := by omega
  have hz2 : ((15 - a - y : ℕ) : ℤ) = 15 - (a : ℤ) - (y : ℤ) := by omega
  zify [ha, hd, ht]
  rw [hz1, hz2]
  nlinarith

lemma CorePaths.symm {V : Type} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V} {L : ℕ}
    (hc : CorePaths G P Q L) : CorePaths G Q P L where
  disj := hc.disj.symm
  indP := hc.indQ
  indQ := hc.indP
  sameP := fun k hL h8 hev u hu v hv hne =>
    by rw [Finset.union_comm]; exact hc.sameQ k hL h8 hev u hu v hv hne
  sameQ := fun k hL h8 hev u hu v hv hne =>
    by rw [Finset.union_comm]; exact hc.sameP k hL h8 hev u hu v hv hne
  opp := fun k hL h9 hodd u hu v hv =>
    by rw [Finset.union_comm]; exact hasSimplePathIn_symm (hc.opp k hL h9 hodd v hv u hu)

/-- Total size `|A'| + |B'|` after the first expansion of `(A, B)`. -/
def firstExpCard (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj] (A B : Finset (Fin 41)) : ℕ :=
  (A ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)).card +
  (B ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)).card

lemma firstExpCard_comm (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj] (A B : Finset (Fin 41)) :
    firstExpCard G B A = firstExpCard G A B := by
  unfold firstExpCard
  have h1 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (A.filter (G.Adj v)).card) =
            Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card) := by
    ext v; simp [and_left_comm]
  have h2 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (B.filter (G.Adj v)).card) =
            Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card) := by
    ext v; simp [and_left_comm]
  rw [h1, h2, Nat.add_comm]


/-- The data set supplied by inequalities (1)–(3). -/
def DenseGeometry (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∃ (a d x y : ℕ) (Z : VS),
    6 ≤ d ∧ d ≤ a ∧ a ≤ 15 ∧ x ≤ 15 - d ∧ y ≤ 15 - a ∧
    (a = 6 → x = 0) ∧ (d = 6 → y = 0) ∧
    13 ≤ Z.card ∧ Z.card ≤ 29 ∧ a + d + x + y + Z.card = 41 ∧
    (∀ C D : VS, DenseSeed G C D → firstExpCard G C D ≤ a + d) ∧
    G.edgeFinset.card + x*y ≤ a*d + (41-a-d) + 9*(x+y) + edges G Z

set_option maxHeartbeats 2000000 in
private theorem dense_geometry_ordered {G : Graph} [DecidableRel G.Adj]
    (hno11 : ¬ (cycleGraph 11 ⊑ G))
    (halpha15 : ∀ I : VS, Ind G I → I.card ≤ 15)
    {A B : VS}
    (hmax : ∀ C D : VS, DenseSeed G C D → firstExpCard G C D ≤ firstExpCard G A B)
    (hA6 : A.card = 6) (hB6 : B.card = 6)
    (hc0 : CorePaths G A B 2)
    (hord : (B ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)).card ≤
            (A ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)).card) :
    DenseGeometry G := by
  -- Step 1: First expansion (A', B') with CorePaths G A' B' 4
  set Y0 := Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card) with hY0_def
  set X0 := Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card) with hX0_def
  set A' := A ∪ Y0 with hA'_def
  set B' := B ∪ X0 with hB'_def
  have hc1 : CorePaths G A' B' 4 := expand_core_preserve_paths hno11 (by omega : 2 ≤ 6) hc0
  have hA_sub : A ⊆ A' := Finset.subset_union_left
  have hB_sub : B ⊆ B' := Finset.subset_union_left
  have ha6 : 6 ≤ A'.card := by have := Finset.card_le_card hA_sub; omega
  have hd6 : 6 ≤ B'.card := by have := Finset.card_le_card hB_sub; omega
  have ha15 : A'.card ≤ 15 := halpha15 A' hc1.indP
  have hd15 : B'.card ≤ 15 := halpha15 B' hc1.indQ
  -- Every v ∉ A' ∪ B' has ≤ 1 neighbor in A and ≤ 1 neighbor in B.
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
  have hW_degA' : ∀ v ∈ W, (A'.filter (G.Adj v)).card ≤ A'.card - 5 := by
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
  have hW_degB' : ∀ v ∈ W, (B'.filter (G.Adj v)).card ≤ B'.card - 5 := by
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
  have hc2 : CorePaths G A'' B'' 6 := expand_core_preserve_paths hno11 (by omega : 4 ≤ 6) hc1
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
  have hA''15 : A''.card ≤ 15 := halpha15 A'' hc2.indP
  have hB''15 : B''.card ≤ 15 := halpha15 B'' hc2.indQ
  have hr2 := branchA_r_ge_13 hno11 halpha15 (by omega : 6 ≤ 8) hc2
  set Z := Finset.univ \ (A'' ∪ B'') with hZ_def
  have hW_card : A'.card + B'.card + W.card = 41 := by
    have h1 := Finset.card_union_of_disjoint (s := A' ∪ B') (t := W) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hc1.disj] at h1
    simpa using h1.symm
  have hZ_card : A''.card + B''.card + Z.card = 41 := by
    have h1 := Finset.card_union_of_disjoint (s := A'' ∪ B'') (t := Z) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hc2.disj] at h1
    simpa using h1.symm
  -- Step 3: Edge count e(A'', B'') ≤ a*d + (a-5)*x + (d-5)*y + x*y
  have he_AB : crossEdges G A'' B'' ≤
      A'.card * B'.card + (A'.card - 5) * X.card + (B'.card - 5) * Y.card + X.card * Y.card := by
    rw [hA''_def, hB''_def, crossEdges_union_left G hdisj_A'Y, crossEdges_union_right G hdisj_B'X,
        crossEdges_union_right G hdisj_B'X]
    have h1 : crossEdges G A' B' ≤ A'.card * B'.card := crossEdges_le_card_mul_card G A' B'
    have h2 : crossEdges G A' X ≤ (A'.card - 5) * X.card := by
      rw [crossEdges_comm, crossEdges_eq_sum_deg]
      calc ∑ v ∈ X, (A'.filter (G.Adj v)).card
          ≤ ∑ _v ∈ X, (A'.card - 5) := Finset.sum_le_sum fun v hv => hW_degA' v (hX_sub_W hv)
        _ = (A'.card - 5) * X.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h3 : crossEdges G Y B' ≤ (B'.card - 5) * Y.card := by
      rw [crossEdges_eq_sum_deg]
      calc ∑ v ∈ Y, (B'.filter (G.Adj v)).card
          ≤ ∑ _v ∈ Y, (B'.card - 5) := Finset.sum_le_sum fun v hv => hW_degB' v (hY_sub_W hv)
        _ = (B'.card - 5) * Y.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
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
  have hc3 := expand_core_preserve_paths hno11 (by omega : 6 ≤ 6) hc2
  have hHP_card : HP.card ≤ 15 - B'.card - X.card := by
    have hdisj : Disjoint B'' HP := by
      rw [Finset.disjoint_left]; intro v hvB hvH
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvH).1).2 (Finset.mem_union_right _ hvB)
    have hle : (B'' ∪ HP).card ≤ 15 := by
      rw [hHP_eq]; exact halpha15 _ hc3.indQ
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  have hHQ_card : HQ.card ≤ 15 - A'.card - Y.card := by
    have hdisj : Disjoint A'' HQ := by
      rw [Finset.disjoint_left]; intro v hvA hvH
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvH).1).2 (Finset.mem_union_left _ hvA)
    have hle : (A'' ∪ HQ).card ≤ 15 := by
      rw [hHQ_eq]; exact halpha15 _ hc3.indP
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
      exact expand_core_separation hno11 (by omega : 6 ≤ 8) hc2 hzNA'' hzNB''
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
      Z.card + Y.card * (15 - B'.card - X.card) + X.card * (15 - A'.card - Y.card) := by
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
    have hm1 : Y.card * HP.card ≤ Y.card * (15 - B'.card - X.card) := Nat.mul_le_mul_left _ hHP_card
    have hm2 : X.card * HQ.card ≤ X.card * (15 - A'.card - Y.card) := Nat.mul_le_mul_left _ hHQ_card
    omega
  -- Step 5: Total edge count decomposition.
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

  have hX0 : A'.card = 6 → X.card = 0 := by
    intro ha
    have hAeq : A' = A := (Finset.eq_of_subset_of_card_le hA_sub (by omega)).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    have h := hW_degA v (hX_sub_W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    rw [hAeq] at hv
    omega
  have hY0 : B'.card = 6 → Y.card = 0 := by
    intro hd
    have hBeq : B' = B := (Finset.eq_of_subset_of_card_le hB_sub (by omega)).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    have h := hW_degB v (hY_sub_W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    rw [hBeq] at hv
    omega
  refine ⟨A'.card, B'.card, X.card, Y.card, Z, hd6, hord, ha15, by omega, by omega,
    hX0, hY0, hr2.1, by omega, by omega, hmax, ?_⟩
  have hcancel := branchA_algebraic_cancellation A'.card B'.card X.card Y.card W.card (edges G Z)
    (by omega) ha15 (by omega) hd15 (by omega) (by omega) (by omega)
  have hWeq : W.card = 41 - A'.card - B'.card := by omega
  have hZeqW : W.card - (X.card + Y.card) = Z.card := by omega
  rw [hZeqW, hWeq] at hcancel
  have h2e := two_mul_edgeFinset_card G
  have h2z := double G Z
  omega

private theorem choose_maximal {α : Type} [Fintype α] (P : α → Prop) (f : α → ℕ)
    (hp : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → f j ≤ f i := by
  classical
  let s := Finset.univ.filter P
  have hn : s.Nonempty := by
    obtain ⟨i,h⟩ := hp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨i, hi, h⟩ := Finset.exists_max_image s f hn
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun j hj =>
    h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

theorem dense_geometry {G : Graph} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 11 ⊑ G))
    (halpha : ∀ I : VS, Ind G I → I.card ≤ 15)
    (hpaths : ∀ A B : VS, DenseSeed G A B → CorePaths G A B 2)
    (hs : ∃ A B : VS, DenseSeed G A B) :
    DenseGeometry G := by
  obtain ⟨⟨A,B⟩,hsAB,h⟩ := choose_maximal
    (fun p : VS × VS => DenseSeed G p.1 p.2) (fun p => firstExpCard G p.1 p.2)
    (by obtain ⟨A,B,h⟩ := hs; exact ⟨(A,B), h⟩)
  have hmax : ∀ C D : VS, DenseSeed G C D → firstExpCard G C D ≤ firstExpCard G A B :=
    fun C D hCD => h (C,D) hCD
  have hc := hpaths A B hsAB
  obtain ⟨_,hA,hB,_⟩ := hsAB
  by_cases hord :
      (B ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)).card ≤
      (A ∪ Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)).card
  · exact dense_geometry_ordered hno halpha hmax hA hB hc hord
  · apply dense_geometry_ordered hno halpha (fun C D hCD => by
      rw [firstExpCard_comm G A B]
      exact hmax C D hCD) hB hA hc.symm
    have h1 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (B.filter (G.Adj v)).card) =
              Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card) := by
      ext v; simp [and_left_comm]
    have h2 : Finset.univ.filter (fun v => v ∉ B ∧ v ∉ A ∧ 2 ≤ (A.filter (G.Adj v)).card) =
              Finset.univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card) := by
      ext v; simp [and_left_comm]
    rw [h1, h2]
    exact le_of_not_ge hord

end C11Extremal
