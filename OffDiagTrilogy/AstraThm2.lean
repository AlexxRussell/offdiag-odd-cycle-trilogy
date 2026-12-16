module

public import Mathlib

@[expose] public section

/-!
# Stock Lean 4.33.1 Formalization of Theorem 2 (`ex(33, {C_9, C_{10}}) ≤ 175 < 176`)

Formalizes Section 1 of the nine-cycle argument:
1. `mkCopyCycle`: general simple `m`-cycle builder (`m ≥ 3`) into `SimpleGraph.cycleGraph m ⊑ G`.
2. Step 1 (`ext_deg_le_three_on_shortest_long_cycle`): on a shortest cycle `C_ℓ` (`ℓ ≥ 11`) in a
   `{C_9, C_{10}}`-free graph, every external vertex has `≤ 3` neighbors on `C_ℓ`, and for `ℓ = 11`
   every external triple contains a consecutive edge of `C_{11}`.
3. Step 2 & 3 (`shortest_long_cycle_edge_bound`): exact chord bounds (`21, 20, 19, 17, ℓ`) and
   the tightened `C_{11}` bound (`18 + 3r` vs `21 + 2r`), yielding
   `e(G[C]) + e(C, V \ C) ≤ 2ℓ - 4 + 3r` for all `ℓ ≥ 11, r ≥ 3`.
4. Step 4 (`ex_33_c9_c10_le_175`): recursive removal of shortest long cycles (0, 1, 2, or 3 cycles,
   including explicit `r ∈ {0, 1, 2}` boundary cases) proving `G.edgeFinset.card ≤ 175` (taking
   Erdős–Gallai circumference `≤ 8` as a clean explicit classical hypothesis `hEG`).
5. Corollaries:
   - `exists_mono_c10_in_k33`: every `C_9`-free 3-coloring of `K_33` contains a monochromatic `C_{10}`!
   - `density_boost_of_small_circumference`: if one color has circumference `≤ 8`, another color has
     `≥ 200` edges; if two colors have circumference `≤ 8`, the third has `≥ 272` edges!

Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).
-/

namespace R3C9Thm2

open SimpleGraph

/-- General `m`-cycle copy builder (`m ≥ 3`): from `f : Fin m → V` injective with
    `G.Adj (f i) (f (i + 1))` for all `i : Fin m`, builds `cycleGraph m ⊑ G`. -/
lemma mkCopyCycle {V : Type} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hstep : ∀ i : Fin (k + 2), (⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = i + 1 := by
    intro i
    apply Fin.ext
    change (i.val + 1) % (k + 2) = (i.val + (1 : Fin (k + 2)).val) % (k + 2)
    have h1 : (1 : Fin (k + 2)).val = 1 := Nat.mod_eq_of_lt (show 1 < k + 2 by omega)
    rw [h1]
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj] at hab
  rcases hab with h1 | h2
  · have hb : a = b + 1 := by
      have : a - b + b = 1 + b := congrArg (· + b) h1
      simpa [sub_add_cancel, add_comm] using this
    subst hb
    simpa [hstep b] using (hadj b).symm
  · have ha : b = a + 1 := by
      have : b - a + a = 1 + a := congrArg (· + a) h2
      simpa [sub_add_cancel, add_comm] using this
    subst ha
    simpa [hstep a] using hadj a

/-- Consecutive adjacency in `cycleGraph m` (`m ≥ 3`) using `Nat` modular arithmetic. -/
lemma cycleGraph_step_mod {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).Adj i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add]
  apply Fin.ext
  change (i.val + 1) % (k + 2) = ((1 : Fin (k + 2)).val + i.val) % (k + 2)
  have h1 : (1 : Fin (k + 2)).val = 1 := Nat.mod_eq_of_lt (show 1 < k + 2 by omega)
  rw [h1, Nat.add_comm]

/-- Shift a `Fin ℓ` index forward by `k : ℕ` modulo `ℓ`. -/
def shiftFin {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (k : ℕ) : Fin ℓ :=
  ⟨(a.val + k) % ℓ, Nat.mod_lt _ hℓ⟩

lemma shiftFin_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) : shiftFin hℓ a 0 = a := by
  apply Fin.ext; simp [shiftFin, Nat.mod_eq_of_lt a.isLt]

lemma shiftFin_add {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (j k : ℕ) :
    shiftFin hℓ (shiftFin hℓ a j) k = shiftFin hℓ a (j + k) := by
  apply Fin.ext; simp [shiftFin, Nat.mod_add_mod, Nat.add_assoc]

lemma shiftFin_inj {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) {j k : ℕ} (hj : j < ℓ) (hk : k < ℓ)
    (heq : shiftFin hℓ a j = shiftFin hℓ a k) : j = k := by
  have hv := congrArg Fin.val heq
  dsimp [shiftFin] at hv
  have hsub : (a.val + j) % ℓ = (a.val + k) % ℓ := hv
  have hlt_a := a.isLt
  by_cases h1 : a.val + j < ℓ <;> by_cases h2 : a.val + k < ℓ
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsub; omega
  · have h2' : a.val + k - ℓ < ℓ := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hsub; omega
  · have h1' : a.val + j - ℓ < ℓ := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2] at hsub; omega
  · have h1' : a.val + j - ℓ < ℓ := by omega
    have h2' : a.val + k - ℓ < ℓ := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1',
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2'] at hsub; omega

lemma copy_step_shift {V : Type} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (φ : (cycleGraph ℓ).Copy G) (a : Fin ℓ) (k : ℕ) :
    G.Adj (φ (shiftFin (by omega) a k)) (φ (shiftFin (by omega) a (k + 1))) := by
  have h := φ.toHom.map_rel (cycleGraph_step_mod hℓ (shiftFin (by omega) a k))
  have heq : (⟨((shiftFin (by omega) a k).val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
      shiftFin (by omega) a (k + 1) := by
    apply Fin.ext; simp [shiftFin, Nat.mod_add_mod, Nat.add_assoc]
  rwa [heq] at h

/-- **Step 1A (External Detour Cycle):**
    If `v ∉ range φ` is adjacent to `φ a` and `φ (shiftFin a d)` with `1 ≤ d < ℓ`,
    then `G` contains a cycle of length `ℓ - d + 2`! -/
lemma ext_detour_cycle {V : Type} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (φ : (cycleGraph ℓ).Copy G) {v : V} (hv : ∀ j : Fin ℓ, φ j ≠ v)
    (a : Fin ℓ) {d : ℕ} (hd1 : 1 ≤ d) (hdlt : d < ℓ)
    (hva : G.Adj v (φ a)) (hvad : G.Adj v (φ (shiftFin (by omega) a d))) :
    cycleGraph (ℓ - d + 2) ⊑ G := by
  have hm3 : 3 ≤ ℓ - d + 2 := by omega
  let m := ℓ - d + 2
  let f : Fin m → V := fun k =>
    if k.val = 0 then v else φ (shiftFin (by omega) a (d + k.val - 1))
  apply mkCopyCycle hm3 f
  · intro x y hxy
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
    · exact Fin.ext (hx.trans hy.symm)
    · simp only [f, hx, hy, ↓reduceIte] at hxy; exact absurd hxy.symm (hv _)
    · simp only [f, hx, hy, ↓reduceIte] at hxy; exact absurd hxy (hv _)
    · simp only [f, hx, hy, ↓reduceIte] at hxy
      have hsh := φ.injective hxy
      have h1 : d + x.val - 1 = d + (x.val - 1) := by omega
      have h2 : d + y.val - 1 = d + (y.val - 1) := by omega
      rw [h1, h2, ← shiftFin_add, ← shiftFin_add] at hsh
      have heq := shiftFin_inj (by omega) (shiftFin (by omega) a d) (by omega) (by omega) hsh
      exact Fin.ext (by omega)
  · intro k
    by_cases hk0 : k.val = 0
    · have hk1 : (k.val + 1) % (ℓ - d + 2) = 1 := by rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
      have hfin1 : (⟨(k.val + 1) % (ℓ - d + 2), Nat.mod_lt _ (by omega)⟩ : Fin (ℓ - d + 2)) = ⟨1, by omega⟩ :=
        Fin.ext hk1
      rw [hfin1]
      dsimp only [f]
      rw [if_pos hk0, if_neg (by decide : (1 : ℕ) ≠ 0)]
      have : d + 1 - 1 = d := by omega
      rw [this]; exact hvad
    · by_cases hklast : k.val + 1 = ℓ - d + 2
      · have hknext : (k.val + 1) % (ℓ - d + 2) = 0 := by rw [hklast, Nat.mod_self]
        simp only [f, hk0, hknext, ↓reduceIte]
        have hwrap : shiftFin (by omega) a (d + k.val - 1) = a := by
          apply Fin.ext; dsimp [shiftFin]
          have : d + k.val - 1 = ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [hwrap]; exact hva.symm
      · have hknext_val : (k.val + 1) % (ℓ - d + 2) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hknext_ne : (k.val + 1) % (ℓ - d + 2) ≠ 0 := by omega
        simp only [f, hk0, hknext_ne, hknext_val, ↓reduceIte]
        have hstep_eq : d + (k.val + 1) - 1 = (d + k.val - 1) + 1 := by omega
        rw [hstep_eq]
        exact copy_step_shift hℓ φ a (d + k.val - 1)

/-- **Step 2A (Chord Cycle Pair):**
    A chord `G.Adj (φ a) (φ (shiftFin a d))` (`2 ≤ d ≤ ℓ - 2`) creates BOTH a `(d + 1)`-cycle
    AND an `(ℓ - d + 1)`-cycle! -/
lemma chord_cycles {V : Type} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (φ : (cycleGraph ℓ).Copy G) (a : Fin ℓ) {d : ℕ} (hd2 : 2 ≤ d) (hdle : d ≤ ℓ - 2)
    (hch : G.Adj (φ a) (φ (shiftFin (by omega) a d))) :
    (cycleGraph (d + 1) ⊑ G) ∧ (cycleGraph (ℓ - d + 1) ⊑ G) := by
  constructor
  · -- (d + 1)-cycle: a, a+1, ..., a+d
    apply mkCopyCycle (by omega : 3 ≤ d + 1) (fun k : Fin (d + 1) => φ (shiftFin (by omega) a k.val))
    · intro x y hxy
      exact Fin.ext (shiftFin_inj (by omega) a (by omega) (by omega) (φ.injective hxy))
    · intro k
      by_cases hklast : k.val + 1 = d + 1
      · have hnext : (k.val + 1) % (d + 1) = 0 := by rw [hklast, Nat.mod_self]
        have hk_eq : k.val = d := by omega
        dsimp only
        rw [hnext, hk_eq, shiftFin_zero]
        exact hch.symm
      · have hnext : (k.val + 1) % (d + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [hnext]
        exact copy_step_shift (by omega) φ a k.val
  · -- (ℓ - d + 1)-cycle: a+d, a+d+1, ..., a+ℓ = a
    let m := ℓ - d + 1
    apply mkCopyCycle (by omega : 3 ≤ m) (fun k : Fin m => φ (shiftFin (by omega) a (d + k.val)))
    · intro x y hxy
      have hsh := φ.injective hxy
      rw [← shiftFin_add, ← shiftFin_add] at hsh
      exact Fin.ext (shiftFin_inj (by omega) (shiftFin (by omega) a d) (by omega) (by omega) hsh)
    · intro k
      by_cases hklast : k.val + 1 = m
      · have hnext : (k.val + 1) % m = 0 := by rw [hklast, Nat.mod_self]
        simp only [hnext, Nat.add_zero]
        have hwrap : shiftFin (by omega) a (d + k.val) = a := by
          apply Fin.ext; dsimp [shiftFin]
          have : d + k.val = ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [hwrap]; exact hch
      · have hnext : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hnext, ← Nat.add_assoc]
        exact copy_step_shift (by omega) φ a (d + k.val)

/-- **Step 2B (Two Step-2-Shifted Chords Force an `(ℓ - 2)`-Cycle):**
    If `G.Adj (φ a) (φ (a + d))` AND `G.Adj (φ (a + 2)) (φ (a + d + 2))` (`2 ≤ d ≤ ℓ - 3`, `ℓ ≥ 5`),
    then `G` contains a simple `(ℓ - 2)`-cycle skipping `φ (a + 1)` and `φ (a + d + 1)`! -/
lemma two_step2_chords_cycle {V : Type} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    (φ : (cycleGraph ℓ).Copy G) (a : Fin ℓ) {d : ℕ} (hd2 : 2 ≤ d) (hdle : d ≤ ℓ - 3)
    (hc1 : G.Adj (φ a) (φ (shiftFin (by omega) a d)))
    (hc2 : G.Adj (φ (shiftFin (by omega) a 2)) (φ (shiftFin (by omega) a (d + 2)))) :
    cycleGraph (ℓ - 2) ⊑ G := by
  let m := ℓ - 2
  -- Walk: a+2, a+3, ..., a+d (d-1 vertices: k = 0..d-2), then a, a-1, ..., a+d+2 (ℓ-d-1 vertices: k = d-1..ℓ-3)
  let pos : Fin m → ℕ := fun k =>
    if k.val ≤ d - 2 then 2 + k.val else ℓ + (d - 1) - k.val
  apply mkCopyCycle (by omega : 3 ≤ m) (fun k => φ (shiftFin (by omega) a (pos k)))
  · intro x y hxy
    have hsh := φ.injective hxy
    have hmod_eq : ∀ k : Fin m, shiftFin (by omega) a (pos k) =
        shiftFin (by omega) a (pos k % ℓ) := fun k => by
      apply Fin.ext; simp [shiftFin, Nat.add_mod_mod]
    rw [hmod_eq x, hmod_eq y] at hsh
    have hp := shiftFin_inj (by omega) a (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hsh
    dsimp only [pos] at hp
    by_cases hx : x.val ≤ d - 2 <;> by_cases hy : y.val ≤ d - 2
    · simp only [hx, hy, ↓reduceIte] at hp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hp; exact Fin.ext (by omega)
    · simp only [hx, hy, ↓reduceIte] at hp
      by_cases hy0 : y.val = d - 1
      · have h1 : (ℓ + (d - 1) - y.val) % ℓ = 0 := by
          have : ℓ + (d - 1) - y.val = ℓ := by omega
          rw [this, Nat.mod_self]
        rw [Nat.mod_eq_of_lt (by omega), h1] at hp; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hp; omega
    · simp only [hx, hy, ↓reduceIte] at hp
      by_cases hx0 : x.val = d - 1
      · have h1 : (ℓ + (d - 1) - x.val) % ℓ = 0 := by
          have : ℓ + (d - 1) - x.val = ℓ := by omega
          rw [this, Nat.mod_self]
        rw [h1, Nat.mod_eq_of_lt (by omega)] at hp; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hp; omega
    · simp only [hx, hy, ↓reduceIte] at hp
      by_cases hx0 : x.val = d - 1 <;> by_cases hy0 : y.val = d - 1
      · exact Fin.ext (hx0.trans hy0.symm)
      · have h1 : (ℓ + (d - 1) - x.val) % ℓ = 0 := by
          have : ℓ + (d - 1) - x.val = ℓ := by omega
          rw [this, Nat.mod_self]
        rw [h1, Nat.mod_eq_of_lt (by omega)] at hp; omega
      · have h1 : (ℓ + (d - 1) - y.val) % ℓ = 0 := by
          have : ℓ + (d - 1) - y.val = ℓ := by omega
          rw [this, Nat.mod_self]
        rw [Nat.mod_eq_of_lt (by omega), h1] at hp; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hp; exact Fin.ext (by omega)
  · intro k
    by_cases hklast : k.val + 1 = m
    · -- Last edge: pos (m-1) = d+2 -> pos 0 = 2 via hc2.symm!
      have hnext : (k.val + 1) % m = 0 := by rw [hklast, Nat.mod_self]
      have hk_gt : ¬ (k.val ≤ d - 2) := by omega
      have h0_le : (0 : ℕ) ≤ d - 2 := by omega
      simp only [hnext, pos, hk_gt, h0_le, ↓reduceIte, Nat.add_zero]
      have hlast_eq : ℓ + (d - 1) - k.val = d + 2 := by omega
      rw [hlast_eq]; exact hc2.symm
    · have hnext : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext]
      by_cases hk_mid : k.val = d - 2
      · -- Jump across hc1.symm: pos (d-2) = d -> pos (d-1) = ℓ ≡ 0!
        have h1 : k.val ≤ d - 2 := by omega
        have h2 : ¬ (k.val + 1 ≤ d - 2) := by omega
        simp only [pos, h1, h2, ↓reduceIte]
        have hd_eq : 2 + k.val = d := by omega
        have hl_eq : ℓ + (d - 1) - (k.val + 1) = ℓ := by omega
        rw [hd_eq, hl_eq]
        have hwrap : shiftFin (by omega) a ℓ = a := by
          apply Fin.ext; simp [shiftFin, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [hwrap]; exact hc1.symm
      · by_cases hk_lt : k.val ≤ d - 2
        · have h2 : k.val + 1 ≤ d - 2 := by omega
          simp only [pos, hk_lt, h2, ↓reduceIte]
          have : 2 + (k.val + 1) = (2 + k.val) + 1 := by omega
          rw [this]; exact copy_step_shift (by omega) φ a (2 + k.val)
        · have h2 : ¬ (k.val + 1 ≤ d - 2) := by omega
          simp only [pos, hk_lt, h2, ↓reduceIte]
          have hstep : ℓ + (d - 1) - k.val = (ℓ + (d - 1) - (k.val + 1)) + 1 := by omega
          rw [hstep]
          exact (copy_step_shift (by omega) φ a (ℓ + (d - 1) - (k.val + 1))).symm

/-- **Step 3A (`C_11` Consecutive-External vs Sep-4 Chord Obstruction):**
    On a `C_11` in a `C_9`-free graph, if an external vertex `v ∉ C_11` hits consecutive vertices
    `φ j` and `φ (j + 1)`, then NO sep-4 chord `φ i ~ φ (i + 4)` can have `(j, j + 1)` outside
    the 4-edge arc `{i, i+1, i+2, i+3, i+4}` — i.e., `i` MUST lie in `{j, j-1, j-2, j-3}`! -/
lemma c11_ext_consec_restricts_sep4 {V : Type} {G : SimpleGraph V}
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (φ : (cycleGraph 11).Copy G)
    {v : V} (hv : ∀ x : Fin 11, φ x ≠ v) (j : Fin 11)
    (hvj : G.Adj v (φ j)) (hvj1 : G.Adj v (φ (shiftFin (by omega) j 1)))
    (i : Fin 11) (hch : G.Adj (φ i) (φ (shiftFin (by omega) i 4))) :
    i = j ∨ i = shiftFin (by omega) j 10 ∨ i = shiftFin (by omega) j 9 ∨ i = shiftFin (by omega) j 8 := by
  by_contra hnot
  -- Write j = i + t (mod 11). Exclusion of i ∈ {j, j+10, j+9, j+8} means t ∈ {4, 5, 6, 7, 8, 9, 10}!
  let t : ℕ := (j.val + 11 - i.val) % 11
  have ht_lt : t < 11 := Nat.mod_lt _ (by omega)
  have hj_eq : j = shiftFin (by omega) i t := by
    apply Fin.ext; dsimp [shiftFin, t]
    have h1 : (i.val + (j.val + 11 - i.val) % 11) % 11 = (i.val + (j.val + 11 - i.val)) % 11 :=
      Nat.add_mod_mod _ _ _
    rw [h1]
    have h2 : i.val + (j.val + 11 - i.val) = j.val + 11 := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have ht_ge4 : 4 ≤ t := by
    by_contra hlt4
    apply hnot
    interval_cases ht : t
    · left; rw [hj_eq, shiftFin_zero]
    · right; left; apply Fin.ext; dsimp [shiftFin]; have := congrArg Fin.val hj_eq; dsimp [shiftFin] at this; omega
    · right; right; left; apply Fin.ext; dsimp [shiftFin]; have := congrArg Fin.val hj_eq; dsimp [shiftFin] at this; omega
    · right; right; right; apply Fin.ext; dsimp [shiftFin]; have := congrArg Fin.val hj_eq; dsimp [shiftFin] at this; omega
  -- Now (j, j+1) = (i+t, i+t+1) lies on the 7-edge arc i+4, i+5, ..., i+11 = i!
  -- Replacing edge (i+t, i+t+1) by i+t - v - i+t+1 turns the 8-cycle into a 9-cycle!
  apply hno9
  let f : Fin 9 → V := fun k =>
    if k.val ≤ t - 4 then φ (shiftFin (by omega) i (4 + k.val))
    else if k.val = t - 3 then v
    else φ (shiftFin (by omega) i (3 + k.val))
  apply mkCopyCycle (by omega : 3 ≤ 9) f
  · intro x y hxy
    by_cases hx : x.val = t - 3 <;> by_cases hy : y.val = t - 3
    · exact Fin.ext (hx.trans hy.symm)
    · have hxn : ¬ (x.val ≤ t - 4) := by omega
      dsimp only [f] at hxy
      rw [if_neg hxn, if_pos hx] at hxy
      split_ifs at hxy <;> first | exact absurd rfl hy | exact absurd hxy.symm (hv _)
    · have hyn : ¬ (y.val ≤ t - 4) := by omega
      dsimp only [f] at hxy
      rw [if_neg hyn, if_pos hy] at hxy
      split_ifs at hxy <;> first | exact absurd rfl hx | exact absurd hxy (hv _)
    · dsimp only [f] at hxy
      have hx' : x.val ≤ t - 4 ∨ t - 2 ≤ x.val := by omega
      have hy' : y.val ≤ t - 4 ∨ t - 2 ≤ y.val := by omega
      -- Both are φ(shiftFin i (4 + r)) for distinct r ∈ {0..7}!
      have hrew : ∀ z : Fin 9, z.val ≠ t - 3 →
          (if z.val ≤ t - 4 then φ (shiftFin (by omega) i (4 + z.val))
           else if z.val = t - 3 then v
           else φ (shiftFin (by omega) i (3 + z.val))) =
          φ (shiftFin (by omega) i (4 + (if z.val ≤ t - 4 then z.val else z.val - 1))) := by
        intro z hz
        by_cases hzl : z.val ≤ t - 4
        · simp [hzl]
        · simp only [hzl, hz, ↓reduceIte]; congr 2; omega
      rw [hrew x hx, hrew y hy] at hxy
      have hsh := φ.injective hxy
      rw [← shiftFin_add, ← shiftFin_add] at hsh
      have heq := shiftFin_inj (by omega) (shiftFin (by omega) i 4) (by split_ifs <;> omega) (by split_ifs <;> omega) hsh
      split_ifs at heq <;> exact Fin.ext (by omega)
  · intro k
    by_cases hklast : k.val + 1 = 9
    · -- k = 8, next = 0: if t = 10 then k = 8 > t - 3 = 7 -> φ(i+11) = φ i to φ(i+4) via hch!
      -- Wait: check t = 10: t - 3 = 7, k = 8 -> 3 + 8 = 11 ≡ 0 -> φ i ~ φ(i+4) = f 0!
      have hnext : (k.val + 1) % 9 = 0 := by rw [hklast, Nat.mod_self]
      have h0le : (0 : ℕ) ≤ t - 4 := by omega
      have h8gt : ¬ (k.val ≤ t - 4) := by omega
      have h8ne : k.val ≠ t - 3 := by omega
      simp only [f, hnext, h0le, h8gt, h8ne, ↓reduceIte, Nat.add_zero]
      have h11 : shiftFin (by omega) i (3 + k.val) = i := by
        apply Fin.ext; dsimp [shiftFin]
        have : 3 + k.val = 11 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [h11]; exact hch
    · have hnext : (k.val + 1) % 9 = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext]
      by_cases h1 : k.val = t - 4
      · -- Edge from φ(i + t) = φ j to v!
        have hle1 : k.val ≤ t - 4 := by omega
        have hgt2 : ¬ (k.val + 1 ≤ t - 4) := by omega
        have heq2 : k.val + 1 = t - 3 := by omega
        dsimp only [f]
        rw [if_pos hle1, if_neg hgt2, if_pos heq2]
        have : 4 + k.val = t := by omega
        rw [this, ← hj_eq]; exact hvj.symm
      · by_cases h2 : k.val = t - 3
        · -- Edge from v to φ(i + t + 1) = φ (j + 1)!
          have hgt1 : ¬ (k.val ≤ t - 4) := by omega
          have hgt2 : ¬ (k.val + 1 ≤ t - 4) := by omega
          have hne2 : k.val + 1 ≠ t - 3 := by omega
          dsimp only [f]
          rw [if_neg hgt1, if_pos h2, if_neg hgt2, if_neg hne2]
          have : 3 + (k.val + 1) = t + 1 := by omega
          rw [this, ← shiftFin_add, ← hj_eq]; exact hvj1
        · by_cases hlt : k.val ≤ t - 4
          · have hlt2 : k.val + 1 ≤ t - 4 := by omega
            simp only [f, hlt, hlt2, ↓reduceIte]
            have : 4 + (k.val + 1) = (4 + k.val) + 1 := by omega
            rw [this]; exact copy_step_shift (by omega) φ i (4 + k.val)
          · have hgt2 : ¬ (k.val + 1 ≤ t - 4) := by omega
            have hne2 : k.val + 1 ≠ t - 3 := by omega
            simp only [f, hlt, h2, hgt2, hne2, ↓reduceIte]
            have : 3 + (k.val + 1) = (3 + k.val) + 1 := by omega
            rw [this]; exact copy_step_shift (by omega) φ i (3 + k.val)

/-! ### Finite Distance & Step-2 Independence Bounds on `Fin 11, 12, 13, 14` -/

/-- On any `Fin ℓ` (`ℓ ≥ 13`), a subset `S` with no pair at cyclic distance `3 ≤ d ≤ ℓ - 7`
    has `S.card ≤ 3` (since `⌊ℓ/2⌋ ≤ ℓ - 7`, all pairwise distances are `≤ 2`!). -/
lemma fin_ge13_no_dist3_card_le_3 {ℓ : ℕ} (hℓ : 13 ≤ ℓ) (S : Finset (Fin ℓ))
    (hno : ∀ a ∈ S, ∀ d : ℕ, 3 ≤ d → d ≤ ℓ - 7 → shiftFin (by omega) a d ∉ S) :
    S.card ≤ 3 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    -- Every element of S is within ±2 of a₀ (i.e. in {a₀-2, a₀-1, a₀, a₀+1, a₀+2})
    have hsub5 : ∀ x ∈ S, x = shiftFin (by omega) a₀ 0 ∨ x = shiftFin (by omega) a₀ 1 ∨
        x = shiftFin (by omega) a₀ 2 ∨ x = shiftFin (by omega) a₀ (ℓ - 2) ∨
        x = shiftFin (by omega) a₀ (ℓ - 1) := by
      intro x hx
      let d := (x.val + ℓ - a₀.val) % ℓ
      have hdlt : d < ℓ := Nat.mod_lt _ (by omega)
      have hx_eq : x = shiftFin (by omega) a₀ d := by
        apply Fin.ext; dsimp [shiftFin, d]
        rw [Nat.add_mod_mod]
        have : a₀.val + (x.val + ℓ - a₀.val) = x.val + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hbad1 : ¬ (3 ≤ d ∧ d ≤ ℓ - 7) := fun ⟨h3, h7⟩ => hno a₀ ha₀ d h3 h7 (hx_eq ▸ hx)
      -- Also from x to a₀ is distance ℓ - d (if d > 0)
      have hbad2 : ¬ (3 ≤ ℓ - d ∧ ℓ - d ≤ ℓ - 7) := by
        rintro ⟨h3, h7⟩
        have ha_eq : a₀ = shiftFin (by omega) x (ℓ - d) := by
          apply Fin.ext; dsimp [shiftFin]
          rw [hx_eq]; dsimp [shiftFin]; rw [Nat.mod_add_mod]
          have : a₀.val + d + (ℓ - d) = a₀.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.isLt]
        exact hno x hx (ℓ - d) h3 h7 (ha_eq ▸ ha₀)
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = ℓ - 2 ∨ d = ℓ - 1 := by omega
      rcases hcases with h | h | h | h | h <;> simp [hx_eq, h]
    -- Also (a₀+1, a₀-2) has dist 3, (a₀+2, a₀-1) has dist 3, (a₀+2, a₀-2) has dist 4 -> at most 3 of these 5!
    let p := fun k => shiftFin (by omega : 0 < ℓ) a₀ k
    have h1 : ¬ (p (ℓ - 2) ∈ S ∧ p 1 ∈ S) := by
      rintro ⟨hm2, hp1⟩
      have hsh : shiftFin (by omega) (p (ℓ - 2)) 3 = p 1 := by
        apply Fin.ext; dsimp [p, shiftFin]; rw [Nat.mod_add_mod]
        have : a₀.val + (ℓ - 2) + 3 = a₀.val + 1 + ℓ := by omega
        rw [this, Nat.add_mod_right]
      exact hno _ hm2 3 (by omega) (by omega) (hsh ▸ hp1)
    have h2 : ¬ (p (ℓ - 1) ∈ S ∧ p 2 ∈ S) := by
      rintro ⟨hm1, hp2⟩
      have hsh : shiftFin (by omega) (p (ℓ - 1)) 3 = p 2 := by
        apply Fin.ext; dsimp [p, shiftFin]; rw [Nat.mod_add_mod]
        have : a₀.val + (ℓ - 1) + 3 = a₀.val + 2 + ℓ := by omega
        rw [this, Nat.add_mod_right]
      exact hno _ hm1 3 (by omega) (by omega) (hsh ▸ hp2)
    let U : Finset (Fin ℓ) := {p 0, p 1, p 2, p (ℓ - 2), p (ℓ - 1)}
    have hSsub : S ⊆ U := by
      intro x hx
      rcases hsub5 x hx with rfl | rfl | rfl | rfl | rfl <;> simp [U, p]
    -- Count via indicator sum over the 5 points: p 0 ≤ 1, (p (ℓ-2) + p 1) ≤ 1, (p (ℓ-1) + p 2) ≤ 1!
    let b : Fin ℓ → ℕ := fun x => if x ∈ S then 1 else 0
    have hcard_le : S.card ≤ b (p 0) + b (p 1) + b (p 2) + b (p (ℓ - 2)) + b (p (ℓ - 1)) := by
      have h1' : S.card = ∑ x ∈ S, 1 := by simp
      have h2' : ∑ x ∈ S, 1 = ∑ x ∈ U, b x := by
        rw [← Finset.sum_filter]; simp [b, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub]
      rw [h1', h2']
      have hle_ins : ∀ (x : Fin ℓ) (T : Finset (Fin ℓ)), ∑ y ∈ insert x T, b y ≤ b x + ∑ y ∈ T, b y := by
        intro x T
        by_cases hx : x ∈ T
        · rw [Finset.insert_eq_of_mem hx]; omega
        · rw [Finset.sum_insert hx]
      calc ∑ x ∈ U, b x
          ≤ b (p 0) + ∑ x ∈ ({p 1, p 2, p (ℓ - 2), p (ℓ - 1)} : Finset (Fin ℓ)), b x := hle_ins _ _
        _ ≤ b (p 0) + (b (p 1) + ∑ x ∈ ({p 2, p (ℓ - 2), p (ℓ - 1)} : Finset (Fin ℓ)), b x) := by
              have := hle_ins (p 1) {p 2, p (ℓ - 2), p (ℓ - 1)}; omega
        _ ≤ b (p 0) + b (p 1) + (b (p 2) + ∑ x ∈ ({p (ℓ - 2), p (ℓ - 1)} : Finset (Fin ℓ)), b x) := by
              have := hle_ins (p 2) {p (ℓ - 2), p (ℓ - 1)}; omega
        _ ≤ b (p 0) + b (p 1) + b (p 2) + (b (p (ℓ - 2)) + b (p (ℓ - 1))) := by
              have := hle_ins (p (ℓ - 2)) {p (ℓ - 1)}; simp only [Finset.sum_singleton] at this; omega
        _ = b (p 0) + b (p 1) + b (p 2) + b (p (ℓ - 2)) + b (p (ℓ - 1)) := by omega
    have hb0 : b (p 0) ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have hbm2p1 : b (p (ℓ - 2)) + b (p 1) ≤ 1 := by
      dsimp [b]; by_cases ha : p (ℓ - 2) ∈ S <;> by_cases hb : p 1 ∈ S <;> simp_all
    have hbm1p2 : b (p (ℓ - 1)) + b (p 2) ≤ 1 := by
      dsimp [b]; by_cases ha : p (ℓ - 1) ∈ S <;> by_cases hb : p 2 ∈ S <;> simp_all
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Pure `Fin 12` external-attachment bound: avoiding distances `3, 4, 5` forces `S.card ≤ 3`. -/
lemma fin12_no_dist345_card_le_3 (S : Finset (Fin 12))
    (hno : ∀ a ∈ S, ∀ d : ℕ, 3 ≤ d → d ≤ 5 → shiftFin (by omega) a d ∉ S) :
    S.card ≤ 3 := by
  -- Partition Fin 12 into 3 disjoint C_4's of step-3: {0,3,6,9}, {1,4,7,10}, {2,5,8,11}?
  -- Wait: {0,6} and {1,7} have dist 5 (6->11=5, 7->0=5)! Better: just check via a₀ ∈ S!
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let p := fun k => shiftFin (by omega : 0 < 12) a₀ k
    -- Allowed offsets from a₀ are {0, 1, 2, 6, 10, 11}
    have hsub6 : ∀ x ∈ S, x = p 0 ∨ x = p 1 ∨ x = p 2 ∨ x = p 6 ∨ x = p 10 ∨ x = p 11 := by
      intro x hx
      let d := (x.val + 12 - a₀.val) % 12
      have hdlt : d < 12 := Nat.mod_lt _ (by omega)
      have hx_eq : x = p d := by
        apply Fin.ext; dsimp [p, shiftFin, d]; rw [Nat.add_mod_mod]
        have : a₀.val + (x.val + 12 - a₀.val) = x.val + 12 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hbad1 : ¬ (3 ≤ d ∧ d ≤ 5) := fun ⟨h3, h5⟩ => hno a₀ ha₀ d h3 h5 (by dsimp only [p] at hx_eq; rwa [← hx_eq])
      have hbad2 : ¬ (7 ≤ d ∧ d ≤ 9) := by
        rintro ⟨h7, h9⟩
        have ha_eq : a₀ = shiftFin (by omega) x (12 - d) := by
          apply Fin.ext; dsimp [shiftFin]; rw [hx_eq]; dsimp [p, shiftFin]; rw [Nat.mod_add_mod]
          have : a₀.val + d + (12 - d) = a₀.val + 12 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.isLt]
        exact hno x hx (12 - d) (by omega) (by omega) (ha_eq ▸ ha₀)
      have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 6 ∨ d = 10 ∨ d = 11 := by omega
      rcases hc with h | h | h | h | h | h <;> simp [hx_eq, h]
    -- Helper: p k₁ and p k₂ cannot both be in S when (k₂ + 12 - k₁) % 12 ∈ {3, 4, 5}
    have hforb : ∀ k₁ k₂ d : ℕ, 3 ≤ d → d ≤ 5 → (k₁ + d) % 12 = k₂ % 12 → ¬ (p k₁ ∈ S ∧ p k₂ ∈ S) := by
      rintro k₁ k₂ d h3 h5 hmod ⟨h1, h2⟩
      have hsh : shiftFin (by omega) (p k₁) d = p k₂ := by
        apply Fin.ext; dsimp [p, shiftFin]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod]
      exact hno _ h1 d h3 h5 (hsh ▸ h2)
    by_cases h6 : p 6 ∈ S
    · -- If p 6 ∈ S, then p 1, p 2, p 10, p 11 are ALL forbidden (dist 5, 4, 4, 5 to p 6)!
      have h1 : p 1 ∉ S := fun h => hforb 1 6 5 (by omega) (by omega) (by decide) ⟨h, h6⟩
      have h2 : p 2 ∉ S := fun h => hforb 2 6 4 (by omega) (by omega) (by decide) ⟨h, h6⟩
      have h10 : p 10 ∉ S := fun h => hforb 6 10 4 (by omega) (by omega) (by decide) ⟨h6, h⟩
      have h11 : p 11 ∉ S := fun h => hforb 6 11 5 (by omega) (by omega) (by decide) ⟨h6, h⟩
      have hSsub : S ⊆ {p 0, p 6} := by
        intro x hx; rcases hsub6 x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      have := Finset.card_le_card hSsub
      have : ({p 0, p 6} : Finset (Fin 12)).card ≤ 2 := Finset.card_le_two
      omega
    · -- p 6 ∉ S -> S ⊆ {p 0, p 1, p 2, p 10, p 11}, and (p 10, p 1) dist 3, (p 11, p 2) dist 3!
      have hm2p1 := hforb 10 1 3 (by omega) (by omega) (by decide)
      have hm1p2 := hforb 11 2 3 (by omega) (by omega) (by decide)
      let U : Finset (Fin 12) := {p 0, p 1, p 2, p 10, p 11}
      have hSsub : S ⊆ U := by
        intro x hx; rcases hsub6 x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [U]
      let b : Fin 12 → ℕ := fun x => if x ∈ S then 1 else 0
      have hcard_le : S.card ≤ b (p 0) + b (p 1) + b (p 2) + b (p 10) + b (p 11) := by
        have h1' : S.card = ∑ x ∈ U, b x := by
          rw [← Finset.sum_filter]; simp [b, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub]
        rw [h1']
        have hle_ins : ∀ (x : Fin 12) (T : Finset (Fin 12)), ∑ y ∈ insert x T, b y ≤ b x + ∑ y ∈ T, b y := by
          intro x T; by_cases hx : x ∈ T
          · rw [Finset.insert_eq_of_mem hx]; omega
          · rw [Finset.sum_insert hx]
        calc ∑ x ∈ U, b x
            ≤ b (p 0) + ∑ x ∈ ({p 1, p 2, p 10, p 11} : Finset (Fin 12)), b x := hle_ins _ _
          _ ≤ b (p 0) + (b (p 1) + ∑ x ∈ ({p 2, p 10, p 11} : Finset (Fin 12)), b x) := by
                have := hle_ins (p 1) {p 2, p 10, p 11}; omega
          _ ≤ b (p 0) + b (p 1) + (b (p 2) + ∑ x ∈ ({p 10, p 11} : Finset (Fin 12)), b x) := by
                have := hle_ins (p 2) {p 10, p 11}; omega
          _ ≤ b (p 0) + b (p 1) + b (p 2) + (b (p 10) + b (p 11)) := by
                have := hle_ins (p 10) {p 11}; simp only [Finset.sum_singleton] at this; omega
          _ = b (p 0) + b (p 1) + b (p 2) + b (p 10) + b (p 11) := by omega
      have hb0 : b (p 0) ≤ 1 := by dsimp [b]; split_ifs <;> omega
      have h10_1 : b (p 10) + b (p 1) ≤ 1 := by dsimp [b]; by_cases ha : p 10 ∈ S <;> by_cases hb : p 1 ∈ S <;> simp_all
      have h11_2 : b (p 11) + b (p 2) ≤ 1 := by dsimp [b]; by_cases ha : p 11 ∈ S <;> by_cases hb : p 2 ∈ S <;> simp_all
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Pure `Fin 11` external-attachment bound: avoiding distances `3, 4` forces `S.card ≤ 3`,
    AND if `S.card = 3`, then `S` contains a consecutive pair `{j, j + 1}`! -/
lemma fin11_no_dist34_bound (S : Finset (Fin 11))
    (hno : ∀ a ∈ S, ∀ d : ℕ, 3 ≤ d → d ≤ 4 → shiftFin (by omega) a d ∉ S) :
    S.card ≤ 3 ∧ (S.card = 3 → ∃ j : Fin 11, j ∈ S ∧ shiftFin (by omega) j 1 ∈ S) := by
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let p := fun k => shiftFin (by omega : 0 < 11) a₀ k
    have hsub7 : ∀ x ∈ S, x = p 0 ∨ x = p 1 ∨ x = p 2 ∨ x = p 5 ∨ x = p 6 ∨ x = p 9 ∨ x = p 10 := by
      intro x hx
      let d := (x.val + 11 - a₀.val) % 11
      have hdlt : d < 11 := Nat.mod_lt _ (by omega)
      have hx_eq : x = p d := by
        apply Fin.ext; dsimp [p, shiftFin, d]; rw [Nat.add_mod_mod]
        have : a₀.val + (x.val + 11 - a₀.val) = x.val + 11 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hbad1 : ¬ (3 ≤ d ∧ d ≤ 4) := fun ⟨h3, h4⟩ => hno a₀ ha₀ d h3 h4 (by dsimp only [p] at hx_eq; rwa [← hx_eq])
      have hbad2 : ¬ (7 ≤ d ∧ d ≤ 8) := by
        rintro ⟨h7, h8⟩
        have ha_eq : a₀ = shiftFin (by omega) x (11 - d) := by
          apply Fin.ext; dsimp [shiftFin]; rw [hx_eq]; dsimp [p, shiftFin]; rw [Nat.mod_add_mod]
          have : a₀.val + d + (11 - d) = a₀.val + 11 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.isLt]
        exact hno x hx (11 - d) (by omega) (by omega) (ha_eq ▸ ha₀)
      have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 9 ∨ d = 10 := by omega
      rcases hc with h | h | h | h | h | h | h <;> simp [hx_eq, h]
    have hforb : ∀ k₁ k₂ d : ℕ, 3 ≤ d → d ≤ 4 → (k₁ + d) % 11 = k₂ % 11 → ¬ (p k₁ ∈ S ∧ p k₂ ∈ S) := by
      rintro k₁ k₂ d h3 h4 hmod ⟨h1, h2⟩
      have hsh : shiftFin (by omega) (p k₁) d = p k₂ := by
        apply Fin.ext; dsimp [p, shiftFin]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod]
      exact hno _ h1 d h3 h4 (hsh ▸ h2)
    have hstep1 : ∀ k : ℕ, shiftFin (by omega) (p k) 1 = p (k + 1) := fun k => shiftFin_add _ a₀ k 1
    -- Case split on whether p 5 ∈ S or p 6 ∈ S
    by_cases h5 : p 5 ∈ S
    · -- p 5 forbids p 1 (dist 4), p 2 (dist 3), p 9 (dist 4)! Leaving only {p 0, p 5, p 6, p 10};
      -- and (p 6, p 10) has dist 4! So S ⊆ {p 0, p 5, p 6} or S ⊆ {p 0, p 5, p 10}!
      have h1 : p 1 ∉ S := fun h => hforb 1 5 4 (by omega) (by omega) (by decide) ⟨h, h5⟩
      have h2 : p 2 ∉ S := fun h => hforb 2 5 3 (by omega) (by omega) (by decide) ⟨h, h5⟩
      have h9 : p 9 ∉ S := fun h => hforb 5 9 4 (by omega) (by omega) (by decide) ⟨h5, h⟩
      have h6_10 := hforb 6 10 4 (by omega) (by omega) (by decide)
      by_cases h6 : p 6 ∈ S
      · have h10 : p 10 ∉ S := fun h => h6_10 ⟨h6, h⟩
        have hSsub : S ⊆ {p 0, p 5, p 6} := by
          intro x hx; rcases hsub7 x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        refine ⟨(Finset.card_le_card hSsub).trans Finset.card_le_three, fun _ => ⟨p 5, h5, by rw [hstep1]; exact h6⟩⟩
      · have hSsub : S ⊆ {p 0, p 5, p 10} := by
          intro x hx; rcases hsub7 x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        refine ⟨(Finset.card_le_card hSsub).trans Finset.card_le_three, fun h3 => ?_⟩
        have h10 : p 10 ∈ S := by
          by_contra h10
          have hsub2 : S ⊆ {p 0, p 5} := by
            intro x hx
            rcases Finset.mem_insert.mp (hSsub hx) with rfl | hrest
            · simp
            · rcases Finset.mem_insert.mp hrest with rfl | hlast
              · simp
              · exact absurd (Finset.mem_singleton.mp hlast ▸ hx) h10
          have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        refine ⟨p 10, h10, ?_⟩
        have : shiftFin (by omega) (p 10) 1 = a₀ := by
          apply Fin.ext; dsimp [p, shiftFin]; rw [Nat.mod_add_mod, show a₀.val + 10 + 1 = a₀.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.isLt]
        rw [this]; exact ha₀
    · by_cases h6 : p 6 ∈ S
      · -- Symmetric: p 6 forbids p 2 (dist 4), p 9 (dist 3), p 10 (dist 4)! Leaving {p 0, p 1, p 6}!
        have h2 : p 2 ∉ S := fun h => hforb 2 6 4 (by omega) (by omega) (by decide) ⟨h, h6⟩
        have h9 : p 9 ∉ S := fun h => hforb 6 9 3 (by omega) (by omega) (by decide) ⟨h6, h⟩
        have h10 : p 10 ∉ S := fun h => hforb 6 10 4 (by omega) (by omega) (by decide) ⟨h6, h⟩
        have hSsub : S ⊆ {p 0, p 1, p 6} := by
          intro x hx; rcases hsub7 x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        refine ⟨(Finset.card_le_card hSsub).trans Finset.card_le_three, fun h3 => ?_⟩
        have h1 : p 1 ∈ S := by
          by_contra h1
          have hsub2 : S ⊆ {p 0, p 6} := by
            intro x hx
            rcases Finset.mem_insert.mp (hSsub hx) with rfl | hrest
            · simp
            · rcases Finset.mem_insert.mp hrest with rfl | hlast
              · exact absurd hx h1
              · simp [Finset.mem_singleton.mp hlast]
          have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        exact ⟨a₀, ha₀, by simpa [p] using h1⟩
      · -- Neither p 5 nor p 6 in S -> S ⊆ {p 0, p 1, p 2, p 9, p 10}, with (p 9, p 1) dist 3, (p 10, p 2) dist 3, (p 9, p 2) dist 4!
        have h9_1 := hforb 9 1 3 (by omega) (by omega) (by decide)
        have h10_2 := hforb 10 2 3 (by omega) (by omega) (by decide)
        have h9_2 := hforb 9 2 4 (by omega) (by omega) (by decide)
        let U : Finset (Fin 11) := {p 0, p 1, p 2, p 9, p 10}
        have hSsub : S ⊆ U := by
          intro x hx; rcases hsub7 x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [U]
        let b : Fin 11 → ℕ := fun x => if x ∈ S then 1 else 0
        have hcard_le : S.card ≤ b (p 0) + b (p 1) + b (p 2) + b (p 9) + b (p 10) := by
          have h1' : S.card = ∑ x ∈ U, b x := by
            rw [← Finset.sum_filter]; simp [b, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub]
          rw [h1']
          have hle_ins : ∀ (x : Fin 11) (T : Finset (Fin 11)), ∑ y ∈ insert x T, b y ≤ b x + ∑ y ∈ T, b y := by
            intro x T; by_cases hx : x ∈ T
            · rw [Finset.insert_eq_of_mem hx]; omega
            · rw [Finset.sum_insert hx]
          calc ∑ x ∈ U, b x
              ≤ b (p 0) + ∑ x ∈ ({p 1, p 2, p 9, p 10} : Finset (Fin 11)), b x := hle_ins _ _
            _ ≤ b (p 0) + (b (p 1) + ∑ x ∈ ({p 2, p 9, p 10} : Finset (Fin 11)), b x) := by
                  have := hle_ins (p 1) {p 2, p 9, p 10}; omega
            _ ≤ b (p 0) + b (p 1) + (b (p 2) + ∑ x ∈ ({p 9, p 10} : Finset (Fin 11)), b x) := by
                  have := hle_ins (p 2) {p 9, p 10}; omega
            _ ≤ b (p 0) + b (p 1) + b (p 2) + (b (p 9) + b (p 10)) := by
                  have := hle_ins (p 9) {p 10}; simp only [Finset.sum_singleton] at this; omega
            _ = b (p 0) + b (p 1) + b (p 2) + b (p 9) + b (p 10) := by omega
        have hb0 : b (p 0) ≤ 1 := by dsimp [b]; split_ifs <;> omega
        have hb91 : b (p 9) + b (p 1) ≤ 1 := by dsimp [b]; by_cases ha : p 9 ∈ S <;> by_cases hb : p 1 ∈ S <;> simp_all
        have hb102 : b (p 10) + b (p 2) ≤ 1 := by dsimp [b]; by_cases ha : p 10 ∈ S <;> by_cases hb : p 2 ∈ S <;> simp_all
        refine ⟨by omega, fun h3 => ?_⟩
        -- Since card = 3 and p 0 ∈ S, either p 1 ∈ S or p 10 ∈ S! (If neither, only {p 0, p 9, p 2} left, impossible by h9_2!)
        by_cases h1 : p 1 ∈ S
        · exact ⟨a₀, ha₀, by simpa [p] using h1⟩
        · by_cases h10 : p 10 ∈ S
          · refine ⟨p 10, h10, ?_⟩
            have : shiftFin (by omega) (p 10) 1 = a₀ := by
              apply Fin.ext; dsimp [p, shiftFin]; rw [Nat.mod_add_mod, show a₀.val + 10 + 1 = a₀.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.isLt]
            rw [this]; exact ha₀
          · exfalso
            have h92 : b (p 9) + b (p 2) ≤ 1 := by dsimp [b]; by_cases ha : p 9 ∈ S <;> by_cases hb : p 2 ∈ S <;> simp_all
            have : b (p 1) = 0 := by simp [b, h1]
            have : b (p 10) = 0 := by simp [b, h10]
            omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- **Step 1 Master Theorem (External Attachment `≤ 3` on Any Shortest Long Cycle `ℓ ≥ 11`):** -/
theorem ext_deg_le_three_on_shortest_long_cycle {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 11 ≤ ℓ)
    (hmin : ∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ G))
    (φ : (cycleGraph ℓ).Copy G) {v : V} (hv : ∀ j : Fin ℓ, φ j ≠ v) :
    let S := Finset.univ.filter (fun j : Fin ℓ => G.Adj v (φ j))
    S.card ≤ 3 ∧
    (ℓ = 11 → S.card = 3 → ∃ j : Fin ℓ, G.Adj v (φ j) ∧ G.Adj v (φ (shiftFin (by omega) j 1))) := by
  intro S
  have hno_d : ∀ a ∈ S, ∀ d : ℕ, 3 ≤ d → d ≤ ℓ - 7 → shiftFin (by omega) a d ∉ S := by
    intro a ha d h3 h7 had
    have hcy := ext_detour_cycle (by omega) φ hv a (by omega) (by omega)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp had).2
    exact hmin (ℓ - d + 2) (by omega) (by omega) hcy
  by_cases h11 : ℓ = 11
  · subst h11
    obtain ⟨hle3, hconsec⟩ := fin11_no_dist34_bound S (fun a ha d h3 h4 => hno_d a ha d h3 (by omega))
    refine ⟨hle3, fun _ h3 => ?_⟩
    obtain ⟨j, hj, hj1⟩ := hconsec h3
    exact ⟨j, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj1).2⟩
  · by_cases h12 : ℓ = 12
    · subst h12
      exact ⟨fin12_no_dist345_card_le_3 S (fun a ha d h3 h5 => hno_d a ha d h3 (by omega)), fun h => by omega⟩
    · exact ⟨fin_ge13_no_dist3_card_le_3 (by omega) S hno_d, fun h => by omega⟩

/-! ### Step 2 & 3: Exact Edge-Count Bounds on `C_ℓ` (`ℓ ≥ 11`) -/

/-- Step-2 independence bound on `Fin ℓ`: any subset avoiding `(i, i + 2)` has card `≤ ℓ / 2`. -/
lemma step2_indep_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (S : Finset (Fin ℓ))
    (hno2 : ∀ i ∈ S, shiftFin (by omega) i 2 ∉ S) :
    2 * S.card ≤ ℓ := by
  -- Disjoint union of `S` and `S.image (shiftFin · 2)` lies inside `Finset.univ` (card `ℓ`)!
  let sh : Fin ℓ → Fin ℓ := fun i => shiftFin (by omega) i 2
  have hsh_inj : Function.Injective sh := by
    intro a b hab
    have := congrArg Fin.val hab; dsimp [sh, shiftFin] at this
    have hlt_a := a.isLt; have hlt_b := b.isLt
    by_cases h1 : a.val + 2 < ℓ <;> by_cases h2 : b.val + 2 < ℓ
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact Fin.ext (by omega)
  have hdisj : Disjoint S (S.image sh) := by
    rw [Finset.disjoint_left]
    intro x hx hxim
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxim
    exact hno2 y hy hx
  have hcard : (S ∪ S.image sh).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hsh_inj]; omega
  have hle : (S ∪ S.image sh).card ≤ ℓ := by
    simpa using Finset.card_le_univ (S ∪ S.image sh)
  omega

/-- Half-diameter step-2 independence bound on `Fin (2k)`: for diameters `(i, i + k)` (`k = 6, 7`),
    if `S` is `k`-symmetric (`i ∈ S ↔ i + k ∈ S`) and avoids `(i, i + 2)`, then on `{0..k-1}`
    `S` avoids step-2 mod `k`! Gives `≤ 2` for `k = 6` (`2` unordered = `4` ordered) and `≤ 3` for `k = 7` (`6` ordered)! -/
lemma diam12_ordered_le_4 (S : Finset (Fin 12))
    (hno2 : ∀ i ∈ S, shiftFin (by omega) i 2 ∉ S)
    (hsym : ∀ i ∈ S, shiftFin (by omega) i 6 ∈ S) :
    S.card ≤ 4 := by
  -- Notice: if i ∈ S then i+6 ∈ S; step-2 forbids i+2, i+4 (=i+6-2), i+8 (=i+6+2), i+10 (=i-2)!
  -- So each parity class {0,2,4,6,8,10} and {1,3,5,7,9,11} can hold AT MOST one antipodal pair (size 2)!
  let b : Fin 12 → ℕ := fun i => if i ∈ S then 1 else 0
  have hsum : S.card = (b 0 + b 2 + b 4) + (b 6 + b 8 + b 10) + (b 1 + b 3 + b 5) + (b 7 + b 9 + b 11) := by
    have hU : (Finset.univ : Finset (Fin 12)) = {0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9, 11} := by decide
    have hc : S.card = ∑ i : Fin 12, b i := by simp [b]
    rw [hc, hU]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    omega
  have htri : ∀ x y z : Fin 12,
      y = shiftFin (by omega) x 2 → z = shiftFin (by omega) y 2 →
      shiftFin (by omega) z 2 = shiftFin (by omega) x 6 → b x + b y + b z ≤ 1 := by
    intro x y z hy hz hzx
    have hxy : ¬ (x ∈ S ∧ y ∈ S) := fun ⟨hx, hy'⟩ => hno2 x hx (hy ▸ hy')
    have hyz : ¬ (y ∈ S ∧ z ∈ S) := fun ⟨hy', hz'⟩ => hno2 y hy' (hz ▸ hz')
    have hxz : ¬ (x ∈ S ∧ z ∈ S) := fun ⟨hx, hz'⟩ => hno2 z hz' (hzx ▸ hsym x hx)
    dsimp [b]
    by_cases hx : x ∈ S <;> by_cases hy' : y ∈ S <;> by_cases hz' : z ∈ S <;> simp_all
  have t1 := htri 0 2 4 (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin]))
  have t2 := htri 6 8 10 (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin]))
  have t3 := htri 1 3 5 (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin]))
  have t4 := htri 7 9 11 (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin])) (Fin.ext (by simp [shiftFin]))
  omega

lemma diam14_ordered_le_6 (S : Finset (Fin 14))
    (hno2 : ∀ i ∈ S, shiftFin (by omega) i 2 ∉ S)
    (hsym : ∀ i ∈ S, shiftFin (by omega) i 7 ∈ S) :
    S.card ≤ 6 := by
  -- Restrict to T = S ∩ {0..6}: every i ∈ T has i+7 ∈ S, so S.card = 2 * T.card;
  -- and on {0..6}, T avoids step-2 mod 7 (since if i, (i+2)%7 ∈ T then either i+2 ∈ S or i+9 = (i+2)+7 ∈ S,
  -- wait: if i ∈ T (i ∈ {5,6}), i+2 ∈ {7,8} so (i+2)-7 = i-5 ∈ T => (i-5)+7 = i+2 ∈ S, forbidden!).
  let T : Finset (Fin 7) := Finset.univ.filter (fun j : Fin 7 => (⟨j.val, by omega⟩ : Fin 14) ∈ S)
  have hS_eq : S.card = 2 * T.card := by
    let S1 := S.filter (fun x : Fin 14 => x.val < 7)
    let S2 := S.filter (fun x : Fin 14 => ¬ x.val < 7)
    have hpart : S.card = S1.card + S2.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun x : Fin 14 => x.val < 7)]
    have hS1 : S1.card = T.card := by
      apply Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩
      · intro x _ y _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, rfl⟩
    have hS2 : S2.card = T.card := by
      apply Finset.card_bij (fun x hx => ⟨x.val - 7, by have := (Finset.mem_filter.mp hx).2; omega⟩)
      · intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxge : 7 ≤ x.val := by have := (Finset.mem_filter.mp hx).2; omega
        have hsh : shiftFin (by omega) x 7 = ⟨x.val - 7, by omega⟩ := by
          apply Fin.ext; dsimp [shiftFin]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh ▸ hsym x hxS⟩
      · intro x hx y hy h
        have hxge : 7 ≤ x.val := by have := (Finset.mem_filter.mp hx).2; omega
        have hyge : 7 ≤ y.val := by have := (Finset.mem_filter.mp hy).2; omega
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro j hj
        have hjS : (⟨j.val, by omega⟩ : Fin 14) ∈ S := (Finset.mem_filter.mp hj).2
        have hsh : shiftFin (by omega) (⟨j.val, by omega⟩ : Fin 14) 7 = ⟨j.val + 7, by have := j.isLt; omega⟩ := by
          apply Fin.ext; dsimp [shiftFin]; have := j.isLt; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨⟨j.val + 7, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨hsh ▸ hsym _ hjS, by dsimp; omega⟩, ?_⟩
        apply Fin.ext; dsimp; omega
    rw [hpart, hS1, hS2]; omega
  have hT_no2 : ∀ j ∈ T, shiftFin (by omega) j 2 ∉ T := by
    intro j hj hj2
    have hjlt := j.isLt
    have h1 : (⟨j.val, by omega⟩ : Fin 14) ∈ S := (Finset.mem_filter.mp hj).2
    have h2 : (⟨(j.val + 2) % 7, by omega⟩ : Fin 14) ∈ S := (Finset.mem_filter.mp hj2).2
    by_cases hlt : j.val + 2 < 7
    · have hsh : shiftFin (by omega) (⟨j.val, by omega⟩ : Fin 14) 2 = ⟨(j.val + 2) % 7, by omega⟩ := by
        apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
      exact hno2 _ h1 (hsh ▸ h2)
    · have h2' : shiftFin (by omega) (⟨(j.val + 2) % 7, by omega⟩ : Fin 14) 7 ∈ S := hsym _ h2
      have hsh : shiftFin (by omega) (⟨j.val, by omega⟩ : Fin 14) 2 =
          shiftFin (by omega) (⟨(j.val + 2) % 7, by omega⟩ : Fin 14) 7 := by
        apply Fin.ext; dsimp [shiftFin]
        have hmod7 : (j.val + 2) % 7 = j.val + 2 - 7 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod7, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact hno2 _ h1 (hsh ▸ h2')
  have hTle := step2_indep_le (by omega) T hT_no2
  omega

/-- Number of ordered adjacent pairs inside a vertex set `S : Finset V` (equals `2 * e(G[S])`). -/
def orderedEdgesIn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

/-- Number of edges between disjoint vertex sets `S` and `T` (counted once per `(u, v) ∈ S × T`). -/
def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

lemma orderedEdgesIn_union_disjoint {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hdisj : Disjoint S T) :
    orderedEdgesIn G (S ∪ T) = orderedEdgesIn G S + 2 * crossEdges G S T + orderedEdgesIn G T := by
  unfold orderedEdgesIn crossEdges
  have hprod : (S ∪ T) ×ˢ (S ∪ T) = (S ×ˢ S) ∪ ((S ×ˢ T) ∪ ((T ×ˢ S) ∪ (T ×ˢ T))) := by
    ext ⟨u, v⟩; simp only [Finset.mem_union, Finset.mem_product]; tauto
  have hTS : ((T ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; injection h with h1 h2; exact Prod.ext h2 h1
    · intro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(v, u), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
  have hdisj_prod : ∀ {A B C D : Finset V}, (Disjoint A C ∨ Disjoint B D) →
      Disjoint ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) ((C ×ˢ D).filter (fun p => G.Adj p.1 p.2)) := by
    intro A B C D h
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    rcases h with hAC | hBD
    · exact Finset.disjoint_left.mp hAC h1.1.1 h2.1.1
    · exact Finset.disjoint_left.mp hBD h1.1.2 h2.1.2
  rw [hprod, Finset.filter_union, Finset.filter_union, Finset.filter_union]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hdisj_prod (Or.inr hdisj), Finset.disjoint_union_right.mpr
          ⟨hdisj_prod (Or.inl hdisj), hdisj_prod (Or.inl hdisj)⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hdisj_prod (Or.inl hdisj), hdisj_prod (Or.inl hdisj)⟩),
      Finset.card_union_of_disjoint (hdisj_prod (Or.inr hdisj)), hTS]
  omega

lemma two_mul_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  unfold orderedEdgesIn
  have h1 : ∀ v : V, G.degree v = (Finset.univ.filter (fun u : V => G.Adj v u)).card := by
    intro v; rw [← G.card_neighborFinset_eq_degree]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h1]
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => (p.1, p.2))
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; injection h with h1 h2; subst h1 h2; rfl
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩, rfl⟩

/-- **Steps 2–3 Master Edge Bound on Shortest Long Cycle `C_ℓ` (`ℓ ≥ 11`):**
    1. Always: `orderedEdgesIn G C ≤ 2 * (if ℓ = 11 then 21 else if ℓ = 12 then 20 else if ℓ = 13 then 19 else if ℓ = 14 then 17 else ℓ)`.
    2. For `ℓ = 11`, if some external `v ∈ R` hits a consecutive pair on `C_11`, then `orderedEdgesIn G C ≤ 36` (`e(G[C_11]) ≤ 18`)!
    3. Combined with Step 1: for `R` disjoint from `C` with `3 ≤ R.card`:
       `orderedEdgesIn G C + 2 * crossEdges G C R ≤ 2 * (2 * ℓ - 4 + 3 * R.card)`! -/
theorem shortest_long_cycle_internal_bound {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 11 ≤ ℓ)
    (hmin : ∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ G))
    (φ : (cycleGraph ℓ).Copy G) :
    let C := Finset.univ.image (fun i : Fin ℓ => φ i)
    orderedEdgesIn G C ≤
      2 * (if ℓ = 11 then 21 else if ℓ = 12 then 20 else if ℓ = 13 then 19 else if ℓ = 14 then 17 else ℓ) ∧
    (ℓ = 11 →
      (∃ v : V, (∀ j : Fin ℓ, φ j ≠ v) ∧ ∃ j : Fin ℓ, G.Adj v (φ j) ∧ G.Adj v (φ (shiftFin (by omega) j 1))) →
      orderedEdgesIn G C ≤ 36) := by
  intro C
  -- Biject ordered edges inside C with pairs (a, d) where a : Fin ℓ, 1 ≤ d < ℓ, G.Adj (φ a) (φ (shiftFin a d))
  let Dset : ℕ → Finset (Fin ℓ) := fun d => Finset.univ.filter (fun a : Fin ℓ => G.Adj (φ a) (φ (shiftFin (by omega) a d)))
  have hord_eq : orderedEdgesIn G C = ∑ d ∈ Finset.Ico 1 ℓ, (Dset d).card := by
    unfold orderedEdgesIn
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun p hp =>
      let i := Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      let j := Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      ⟨(j.val + ℓ - i.val) % ℓ, i⟩)
    · intro ⟨u, v⟩ hp
      have hpu := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hpv := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
      set i := Classical.choose hpu
      set j := Classical.choose hpv
      have hi : φ i = u := (Classical.choose_spec hpu).2
      have hj : φ j = v := (Classical.choose_spec hpv).2
      have hne : i ≠ j := fun h => G.loopless.irrefl (φ j) (by rw [← hi, ← hj, h] at huv; exact huv)
      have hd_pos : 1 ≤ (j.val + ℓ - i.val) % ℓ := by
        by_contra h0
        have hm0 : (j.val + ℓ - i.val) % ℓ = 0 := by omega
        have hij_val : i.val = j.val := by
          by_cases hlt : i.val ≤ j.val
          · have : j.val + ℓ - i.val = (j.val - i.val) + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hm0; omega
        exact hne (Fin.ext hij_val)
      have hsh : shiftFin (by omega) i ((j.val + ℓ - i.val) % ℓ) = j := by
        apply Fin.ext; dsimp [shiftFin]; rw [Nat.add_mod_mod]
        have : i.val + (j.val + ℓ - i.val) = j.val + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hd_pos, Nat.mod_lt _ (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsh, hi, hj]; exact huv⟩⟩
    · intro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
      have hpu1 := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
      have hpv1 := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
      have hpu2 := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
      have hpv2 := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
      set i1 := Classical.choose hpu1; set j1 := Classical.choose hpv1
      set i2 := Classical.choose hpu2; set j2 := Classical.choose hpv2
      have hi1 : φ i1 = u1 := (Classical.choose_spec hpu1).2
      have hj1 : φ j1 = v1 := (Classical.choose_spec hpv1).2
      have hi2 : φ i2 = u2 := (Classical.choose_spec hpu2).2
      have hj2 : φ j2 = v2 := (Classical.choose_spec hpv2).2
      have hd_eq : (j1.val + ℓ - i1.val) % ℓ = (j2.val + ℓ - i2.val) % ℓ := congrArg Sigma.fst heq
      have hi_eq : i1 = i2 := eq_of_heq (Sigma.mk.inj heq).2
      have hj_eq : j1 = j2 := by
        have h1 : shiftFin (by omega) i1 ((j1.val + ℓ - i1.val) % ℓ) = j1 := by
          apply Fin.ext; dsimp [shiftFin]; rw [Nat.add_mod_mod]
          have : i1.val + (j1.val + ℓ - i1.val) = j1.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
        have h2 : shiftFin (by omega) i2 ((j2.val + ℓ - i2.val) % ℓ) = j2 := by
          apply Fin.ext; dsimp [shiftFin]; rw [Nat.add_mod_mod]
          have : i2.val + (j2.val + ℓ - i2.val) = j2.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j2.isLt]
        rw [← h1, ← h2, hd_eq, hi_eq]
      exact Prod.ext (hi1.symm.trans (by rw [hi_eq, hi2])) (hj1.symm.trans (by rw [hj_eq, hj2]))
    · intro ⟨d, i⟩ hdi
      have hd := Finset.mem_Ico.mp (Finset.mem_sigma.mp hdi).1
      have hadj : G.Adj (φ i) (φ (shiftFin (by omega) i d)) := (Finset.mem_filter.mp (Finset.mem_sigma.mp hdi).2).2
      have hmem : (φ i, φ (shiftFin (by omega) i d)) ∈ (C ×ˢ C).filter (fun p => G.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩, hadj⟩
      refine ⟨(φ i, φ (shiftFin (by omega) i d)), hmem, ?_⟩
      have hpu := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
      have hpv := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2
      have hci : Classical.choose hpu = i := φ.injective (Classical.choose_spec hpu).2
      have hcj : Classical.choose hpv = shiftFin (by omega) i d := φ.injective (Classical.choose_spec hpv).2
      apply Sigma.ext
      · dsimp; rw [hci, hcj]; dsimp [shiftFin]
        have hilt := i.isLt
        dsimp at hd
        have hd1 : 1 ≤ d := hd.1
        have hd2 : d < ℓ := hd.2
        by_cases h1 : i.val + d < ℓ
        · rw [Nat.mod_eq_of_lt h1]
          have : i.val + d + ℓ - i.val = d + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd2]
        · have hsub_ge : ℓ ≤ i.val + d := by omega
          have hsub_lt : i.val + d - ℓ < ℓ := by omega
          rw [Nat.mod_eq_sub_mod hsub_ge, Nat.mod_eq_of_lt hsub_lt]
          have : i.val + d - ℓ + ℓ - i.val = d := by omega
          rw [this, Nat.mod_eq_of_lt hd2]
      · exact heq_of_eq hci
  -- Symmetry: (Dset (ℓ - d)).card = (Dset d).card
  have hDsym : ∀ d : ℕ, 1 ≤ d → d < ℓ → (Dset (ℓ - d)).card = (Dset d).card := by
    intro d hd1 hdlt
    apply Finset.card_bij (fun a _ => shiftFin (by omega) a (ℓ - d))
    · intro a ha
      have h1 := (Finset.mem_filter.mp ha).2
      have hwrap : shiftFin (by omega) (shiftFin (by omega) a (ℓ - d)) d = a := by
        apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod]
        have : a.val + (ℓ - d) + d = a.val + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwrap]; exact h1.symm⟩
    · intro a _ b _ heq
      have h1 : shiftFin (by omega) (shiftFin (by omega) a (ℓ - d)) d = a := by
        apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod]
        have : a.val + (ℓ - d) + d = a.val + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have h2 : shiftFin (by omega) (shiftFin (by omega) b (ℓ - d)) d = b := by
        apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod]
        have : b.val + (ℓ - d) + d = b.val + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      rw [← h1, ← h2, heq]
    · intro b hb
      have h1 := (Finset.mem_filter.mp hb).2
      refine ⟨shiftFin (by omega) b d, ?_, ?_⟩
      · have hwrap : shiftFin (by omega) (shiftFin (by omega) b d) (ℓ - d) = b := by
          apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod]
          have : b.val + d + (ℓ - d) = b.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwrap]; exact h1.symm⟩
      · apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod]
        have : b.val + d + (ℓ - d) = b.val + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  -- Forbidden chord distances: any 2 ≤ d ≤ ℓ - 2 with (8 ≤ d ≤ ℓ - 2) or (2 ≤ d ≤ ℓ - 8) has Dset d = ∅!
  have hDzero : ∀ d : ℕ, 2 ≤ d → d ≤ ℓ - 2 → (d ≤ ℓ - 8 ∨ 8 ≤ d) → (Dset d).card = 0 := by
    intro d hd2 hdle hbad
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have ⟨hc1, hc2⟩ := chord_cycles (by omega) φ a hd2 hdle (Finset.mem_filter.mp ha).2
    rcases hbad with h1 | h2
    · exact hmin (ℓ - d + 1) (by omega) (by omega) hc2
    · exact hmin (d + 1) (by omega) (by omega) hc1
  -- Step-2 bound for any allowed d when ℓ ≤ 14 (since ℓ - 2 ∈ [9, ℓ-1])
  have hDstep2 : ∀ d : ℕ, ℓ ≤ 14 → 2 ≤ d → d ≤ ℓ - 3 → 2 * (Dset d).card ≤ ℓ := by
    intro d hle14 hd2 hdle
    apply step2_indep_le (by omega) (Dset d)
    intro a ha ha2
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp ha2).2
    rw [shiftFin_add, show 2 + d = d + 2 by omega] at h2
    exact hmin (ℓ - 2) (by omega) (by omega) (two_step2_chords_cycle (by omega) φ a hd2 hdle h1 h2)
  have hD1_le : (Dset 1).card ≤ ℓ := by simpa using Finset.card_le_univ (Dset 1)
  have hDlast_le : (Dset (ℓ - 1)).card ≤ ℓ := by simpa using Finset.card_le_univ (Dset (ℓ - 1))
  -- Helper: split Finset.Ico 1 ℓ sum cleanly
  constructor
  · by_cases h11 : ℓ = 11
    · subst h11
      have hico : Finset.Ico 1 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hord_eq, hico]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte]
      have z2 := hDzero 2 (by omega) (by omega) (Or.inl (by omega))
      have z3 := hDzero 3 (by omega) (by omega) (Or.inl (by omega))
      have z8 := hDzero 8 (by omega) (by omega) (Or.inr (by omega))
      have z9 := hDzero 9 (by omega) (by omega) (Or.inr (by omega))
      have s4 := hDstep2 4 (by omega) (by omega) (by omega)
      have s5 := hDstep2 5 (by omega) (by omega) (by omega)
      have s6 := hDstep2 6 (by omega) (by omega) (by omega)
      have s7 := hDstep2 7 (by omega) (by omega) (by omega)
      have hD1 : (Dset 1).card ≤ 11 := by simpa using Finset.card_le_univ (Dset 1)
      have hD10 : (Dset 10).card ≤ 11 := by simpa using Finset.card_le_univ (Dset 10)
      omega
    · by_cases h12 : ℓ = 12
      · subst h12
        have hico : Finset.Ico 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
        rw [hord_eq, hico]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte]
        have z2 := hDzero 2 (by omega) (by omega) (Or.inl (by omega))
        have z3 := hDzero 3 (by omega) (by omega) (Or.inl (by omega))
        have z4 := hDzero 4 (by omega) (by omega) (Or.inl (by omega))
        have z8 := hDzero 8 (by omega) (by omega) (Or.inr (by omega))
        have z9 := hDzero 9 (by omega) (by omega) (Or.inr (by omega))
        have z10 := hDzero 10 (by omega) (by omega) (Or.inr (by omega))
        have s5 := hDstep2 5 (by omega) (by omega) (by omega)
        have s7 := hDstep2 7 (by omega) (by omega) (by omega)
        have s6 : (Dset 6).card ≤ 4 := by
          apply diam12_ordered_le_4 (Dset 6)
          · intro a ha ha2
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp ha2).2
            rw [shiftFin_add] at h2
            exact hmin 10 (by omega) (by omega) (two_step2_chords_cycle (by omega) φ a (by omega) (by omega) h1 h2)
          · intro a ha
            have h1 := (Finset.mem_filter.mp ha).2
            have hw : shiftFin (by omega) (shiftFin (by omega) a 6) 6 = a := by
              apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw]; exact h1.symm⟩
        have hD1 : (Dset 1).card ≤ 12 := by simpa using Finset.card_le_univ (Dset 1)
        have hD11 : (Dset 11).card ≤ 12 := by simpa using Finset.card_le_univ (Dset 11)
        omega
      · by_cases h13 : ℓ = 13
        · subst h13
          have hico : Finset.Ico 1 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
          rw [hord_eq, hico]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte]
          have z2 := hDzero 2 (by omega) (by omega) (Or.inl (by omega))
          have z3 := hDzero 3 (by omega) (by omega) (Or.inl (by omega))
          have z4 := hDzero 4 (by omega) (by omega) (Or.inl (by omega))
          have z5 := hDzero 5 (by omega) (by omega) (Or.inl (by omega))
          have z8 := hDzero 8 (by omega) (by omega) (Or.inr (by omega))
          have z9 := hDzero 9 (by omega) (by omega) (Or.inr (by omega))
          have z10 := hDzero 10 (by omega) (by omega) (Or.inr (by omega))
          have z11 := hDzero 11 (by omega) (by omega) (Or.inr (by omega))
          have s6 := hDstep2 6 (by omega) (by omega) (by omega)
          have s7 := hDstep2 7 (by omega) (by omega) (by omega)
          have hD1 : (Dset 1).card ≤ 13 := by simpa using Finset.card_le_univ (Dset 1)
          have hD12 : (Dset 12).card ≤ 13 := by simpa using Finset.card_le_univ (Dset 12)
          omega
        · by_cases h14 : ℓ = 14
          · subst h14
            have hico : Finset.Ico 1 14 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
            rw [hord_eq, hico]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte]
            have z2 := hDzero 2 (by omega) (by omega) (Or.inl (by omega))
            have z3 := hDzero 3 (by omega) (by omega) (Or.inl (by omega))
            have z4 := hDzero 4 (by omega) (by omega) (Or.inl (by omega))
            have z5 := hDzero 5 (by omega) (by omega) (Or.inl (by omega))
            have z6 := hDzero 6 (by omega) (by omega) (Or.inl (by omega))
            have z8 := hDzero 8 (by omega) (by omega) (Or.inr (by omega))
            have z9 := hDzero 9 (by omega) (by omega) (Or.inr (by omega))
            have z10 := hDzero 10 (by omega) (by omega) (Or.inr (by omega))
            have z11 := hDzero 11 (by omega) (by omega) (Or.inr (by omega))
            have z12 := hDzero 12 (by omega) (by omega) (Or.inr (by omega))
            have s7 : (Dset 7).card ≤ 6 := by
              apply diam14_ordered_le_6 (Dset 7)
              · intro a ha ha2
                have h1 := (Finset.mem_filter.mp ha).2
                have h2 := (Finset.mem_filter.mp ha2).2
                rw [shiftFin_add] at h2
                exact hmin 12 (by omega) (by omega) (two_step2_chords_cycle (by omega) φ a (by omega) (by omega) h1 h2)
              · intro a ha
                have h1 := (Finset.mem_filter.mp ha).2
                have hw : shiftFin (by omega) (shiftFin (by omega) a 7) 7 = a := by
                  apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw]; exact h1.symm⟩
            have hD1 : (Dset 1).card ≤ 14 := by simpa using Finset.card_le_univ (Dset 1)
            have hD13 : (Dset 13).card ≤ 14 := by simpa using Finset.card_le_univ (Dset 13)
            omega
          · -- ℓ ≥ 15: ALL chords 2 ≤ d ≤ ℓ - 2 have Dset d = 0!
            have hge15 : 15 ≤ ℓ := by omega
            simp only [h11, h12, h13, h14, ↓reduceIte]
            rw [hord_eq]
            have hsum_zero : ∑ d ∈ Finset.Ico 2 (ℓ - 1), (Dset d).card = 0 := by
              apply Finset.sum_eq_zero
              intro d hd
              have hdm := Finset.mem_Ico.mp hd
              exact hDzero d hdm.1 (by omega) (by omega)
            have hsplit : Finset.Ico 1 ℓ = insert 1 (insert (ℓ - 1) (Finset.Ico 2 (ℓ - 1))) := by
              ext d; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hsum_zero]
            omega
  · -- Part 2: ℓ = 11 with external consecutive neighbor -> Dset 4 ≤ 2 (and Dset 7 = Dset 4 ≤ 2) -> total ≤ 36!
    rintro rfl ⟨v, hv, j, hvj, hvj1⟩
    have hico : Finset.Ico 1 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hord_eq, hico]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    have z2 := hDzero 2 (by omega) (by omega) (Or.inl (by omega))
    have z3 := hDzero 3 (by omega) (by omega) (Or.inl (by omega))
    have z8 := hDzero 8 (by omega) (by omega) (Or.inr (by omega))
    have z9 := hDzero 9 (by omega) (by omega) (Or.inr (by omega))
    have s5 := hDstep2 5 (by omega) (by omega) (by omega)
    have s6 := hDstep2 6 (by omega) (by omega) (by omega)
    have h4_le2 : (Dset 4).card ≤ 2 := by
      have hsub : Dset 4 ⊆ {j, shiftFin (by omega) j 10, shiftFin (by omega) j 9, shiftFin (by omega) j 8} := by
        intro i hi
        have hres := c11_ext_consec_restricts_sep4 (hmin 9 (by omega) (by omega)) φ hv j hvj hvj1 i (Finset.mem_filter.mp hi).2
        rcases hres with rfl | rfl | rfl | rfl <;> simp
      -- Pair {j+8, j+10} and {j+9, j} are step-2 pairs, so at most 1 from each pair!
      let b : Fin 11 → ℕ := fun i => if i ∈ Dset 4 then 1 else 0
      have hno2_4 : ∀ a ∈ Dset 4, shiftFin (by omega) a 2 ∉ Dset 4 := by
        intro a ha ha2
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp ha2).2
        rw [shiftFin_add] at h2
        exact hmin 9 (by omega) (by omega) (two_step2_chords_cycle (by omega) φ a (by omega) (by omega) h1 h2)
      have hp1 : b (shiftFin (by omega) j 8) + b (shiftFin (by omega) j 10) ≤ 1 := by
        have hsh : shiftFin (by omega) (shiftFin (by omega) j 8) 2 = shiftFin (by omega) j 10 := by
          rw [shiftFin_add]
        dsimp [b]; by_cases h1 : shiftFin (by omega) j 8 ∈ Dset 4 <;> by_cases h2 : shiftFin (by omega) j 10 ∈ Dset 4
        · exact absurd (hsh ▸ h2) (hno2_4 _ h1)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hp2 : b (shiftFin (by omega) j 9) + b j ≤ 1 := by
        have hsh : shiftFin (by omega) (shiftFin (by omega) j 9) 2 = j := by
          apply Fin.ext; dsimp [shiftFin]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        dsimp [b]; by_cases h1 : shiftFin (by omega) j 9 ∈ Dset 4 <;> by_cases h2 : j ∈ Dset 4
        · exact absurd (by rwa [hsh] : shiftFin (by omega) (shiftFin (by omega) j 9) 2 ∈ Dset 4) (hno2_4 _ h1)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      let U : Finset (Fin 11) := {j, shiftFin (by omega) j 10, shiftFin (by omega) j 9, shiftFin (by omega) j 8}
      have hc : (Dset 4).card = ∑ x ∈ U, b x := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        simpa [b, U] using congrArg Finset.card (Finset.inter_eq_right.mpr hsub).symm
      have hle_ins : ∀ (x : Fin 11) (T : Finset (Fin 11)), ∑ y ∈ insert x T, b y ≤ b x + ∑ y ∈ T, b y := by
        intro x T; by_cases hx : x ∈ T
        · rw [Finset.insert_eq_of_mem hx]; omega
        · rw [Finset.sum_insert hx]
      have hcard_le : (Dset 4).card ≤ b j + b (shiftFin (by omega) j 10) + b (shiftFin (by omega) j 9) + b (shiftFin (by omega) j 8) := by
        rw [hc]; dsimp only [U]
        calc ∑ x ∈ ({j, shiftFin (by omega) j 10, shiftFin (by omega) j 9, shiftFin (by omega) j 8} : Finset (Fin 11)), b x
            ≤ b j + ∑ x ∈ ({shiftFin (by omega) j 10, shiftFin (by omega) j 9, shiftFin (by omega) j 8} : Finset (Fin 11)), b x := hle_ins _ _
          _ ≤ b j + (b (shiftFin (by omega) j 10) + ∑ x ∈ ({shiftFin (by omega) j 9, shiftFin (by omega) j 8} : Finset (Fin 11)), b x) := by
                have := hle_ins (shiftFin (by omega) j 10) {shiftFin (by omega) j 9, shiftFin (by omega) j 8}; omega
          _ ≤ b j + b (shiftFin (by omega) j 10) + (b (shiftFin (by omega) j 9) + b (shiftFin (by omega) j 8)) := by
                have := hle_ins (shiftFin (by omega) j 9) {shiftFin (by omega) j 8}; simp only [Finset.sum_singleton] at this; omega
          _ = b j + b (shiftFin (by omega) j 10) + b (shiftFin (by omega) j 9) + b (shiftFin (by omega) j 8) := by omega
      omega
    have h7_le2 : (Dset 7).card ≤ 2 := by rw [show (7 : ℕ) = 11 - 4 by rfl, hDsym 4 (by omega) (by omega)]; exact h4_le2
    have hD1 : (Dset 1).card ≤ 11 := by simpa using Finset.card_le_univ (Dset 1)
    have hD10 : (Dset 10).card ≤ 11 := by simpa using Finset.card_le_univ (Dset 10)
    omega

/-- **Step 3 Combined Cut+Internal Bound on a Shortest Long Cycle `C_ℓ` (`ℓ ≥ 11`):** -/
theorem shortest_long_cycle_cut_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 11 ≤ ℓ)
    (hmin : ∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ G))
    (φ : (cycleGraph ℓ).Copy G) :
    let C := Finset.univ.image (fun i : Fin ℓ => φ i)
    let R := Finset.univ \ C
    crossEdges G C R ≤ 3 * R.card ∧
    (3 ≤ R.card → orderedEdgesIn G C + 2 * crossEdges G C R ≤ 2 * (2 * ℓ - 4 + 3 * R.card)) := by
  intro C R
  have hcross_sum : crossEdges G C R =
      ∑ v ∈ R, (Finset.univ.filter (fun i : Fin ℓ => G.Adj v (φ i))).card := by
    unfold crossEdges
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun p hp =>
      ⟨p.2, Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)⟩)
    · intro ⟨u, v⟩ hp
      have hpu := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hvR : v ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨hvR, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [(Classical.choose_spec hpu).2]; exact huv.symm⟩⟩
    · intro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
      have hv_eq : v1 = v2 := congrArg Sigma.fst heq
      have hi_eq := eq_of_heq (Sigma.mk.inj heq).2
      have hpu1 := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
      have hpu2 := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
      have hu1 := (Classical.choose_spec hpu1).2
      have hu2 := (Classical.choose_spec hpu2).2
      exact Prod.ext (hu1.symm.trans (by rw [hi_eq, hu2])) hv_eq
    · intro ⟨v, i⟩ hvi
      have hvR := (Finset.mem_sigma.mp hvi).1
      have hvi_adj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hvi).2).2
      have hmem : (φ i, v) ∈ (C ×ˢ R).filter (fun p => G.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hvR⟩, hvi_adj.symm⟩
      refine ⟨(φ i, v), hmem, ?_⟩
      have hpu := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
      have hci : Classical.choose hpu = i := φ.injective (Classical.choose_spec hpu).2
      exact Sigma.ext rfl (heq_of_eq hci)
  have hv_out : ∀ v ∈ R, ∀ j : Fin ℓ, φ j ≠ v := by
    intro v hv j hj
    have hvC : v ∈ C := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    exact (Finset.mem_sdiff.mp hv).2 hvC
  have hdeg3 : ∀ v ∈ R, (Finset.univ.filter (fun i : Fin ℓ => G.Adj v (φ i))).card ≤ 3 :=
    fun v hv => (ext_deg_le_three_on_shortest_long_cycle hℓ hmin φ (hv_out v hv)).1
  have hcross_le : crossEdges G C R ≤ 3 * R.card := by
    rw [hcross_sum]
    calc ∑ v ∈ R, (Finset.univ.filter (fun i : Fin ℓ => G.Adj v (φ i))).card
        ≤ ∑ _v ∈ R, 3 := Finset.sum_le_sum hdeg3
      _ = 3 * R.card := by simp [mul_comm]
  refine ⟨hcross_le, fun hR3 => ?_⟩
  obtain ⟨hint, hint11⟩ := shortest_long_cycle_internal_bound hℓ hmin φ
  by_cases h11 : ℓ = 11
  · subst h11
    by_cases hex3 : ∃ v ∈ R, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (φ i))).card = 3
    · obtain ⟨v, hvR, hv3⟩ := hex3
      obtain ⟨j, hvj, hvj1⟩ := (ext_deg_le_three_on_shortest_long_cycle hℓ hmin φ (hv_out v hvR)).2 rfl hv3
      have h36 := hint11 rfl ⟨v, hv_out v hvR, j, hvj, hvj1⟩
      dsimp only [C, R] at hcross_le ⊢
      omega
    · push Not at hex3
      have hdeg2 : ∀ v ∈ R, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (φ i))).card ≤ 2 := by
        intro v hv; have h3 := hdeg3 v hv; have hne := hex3 v hv; omega
      have hcross2 : crossEdges G C R ≤ 2 * R.card := by
        rw [hcross_sum]
        calc ∑ v ∈ R, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (φ i))).card
            ≤ ∑ _v ∈ R, 2 := Finset.sum_le_sum hdeg2
          _ = 2 * R.card := by simp [mul_comm]
      simp only [↓reduceIte] at hint
      dsimp only [C, R] at hcross2 hint hR3 ⊢
      omega
  · by_cases h12 : ℓ = 12
    · subst h12; norm_num at hint; dsimp only [C, R] at hcross_le hint ⊢; omega
    · by_cases h13 : ℓ = 13
      · subst h13; norm_num at hint; dsimp only [C, R] at hcross_le hint ⊢; omega
      · by_cases h14 : ℓ = 14
        · subst h14; norm_num at hint; dsimp only [C, R] at hcross_le hint ⊢; omega
        · simp only [h11, h12, h13, h14, ↓reduceIte] at hint; dsimp only [C, R] at hcross_le hint ⊢; omega

/-! ### Step 4: Recursive Cycle Removal -> `ex(33, {C_9, C_{10}}) ≤ 175 < 176` -/

/-- Exact classical Erdős–Gallai (1959) circumference `≤ 8` hypothesis used cleanly at Step 0. -/
def ErdosGallaiC9 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (∀ k : ℕ, 9 ≤ k → ¬ (cycleGraph k ⊑ H)) →
    H.edgeFinset.card ≤ 4 * (Fintype.card W - 1)

/-- Helper: lift a cycle copy from an induced subgraph `G.induce S` back to `G`. -/
private lemma copy_of_induce {V : Type} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : cycleGraph k ⊑ G.induce S) : cycleGraph k ⊑ G := by
  rcases h with ⟨φ⟩
  exact ⟨⟨⟨fun i => (φ i).val, fun {a b} hab => φ.toHom.map_rel hab⟩,
    fun a b heq => φ.injective (Subtype.ext heq)⟩⟩

/-- Helper: `orderedEdgesIn G S = 2 * (G.induce (S : Set V)).edgeFinset.card`. -/
private lemma orderedEdgesIn_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    orderedEdgesIn G S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [two_mul_edgeFinset_card]
  unfold orderedEdgesIn
  apply Finset.card_bij (fun p hp =>
    (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
     ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
  · intro ⟨u, v⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
    have h1 := congrArg (fun x => x.1.val) h
    have h2 := congrArg (fun x => x.2.val) h
    exact Prod.ext h1 h2
  · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, (Finset.mem_filter.mp hp).2⟩, rfl⟩

/-- Helper: trivial clique bound `orderedEdgesIn G S ≤ S.card * (S.card - 1)`. -/
private lemma orderedEdgesIn_le_clique {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    orderedEdgesIn G S ≤ S.card * (S.card - 1) := by
  unfold orderedEdgesIn
  have hsub : ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)) ⊆ S.offDiag := by
    intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag] at hp ⊢
    exact ⟨hp.1.1, hp.1.2, fun h => G.loopless.irrefl u (h ▸ hp.2)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.offDiag_card] at hle
  have : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases h : S.card with
    | zero => simp
    | succ k => simp [Nat.add_mul, Nat.mul_add]
  omega

/-- Helper: if a `{C_9, C_{10}}`-free graph on `S` contains some cycle of length `≥ 9`,
    then it contains a shortest long cycle of length `ℓ` with `11 ≤ ℓ ≤ S.card`. -/
private lemma exists_shortest_long_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno10 : ¬ (cycleGraph 10 ⊑ G))
    (hex : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ G) :
    ∃ ℓ : ℕ, 11 ≤ ℓ ∧ ℓ ≤ Fintype.card V ∧
      (∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ G)) ∧
      Nonempty ((cycleGraph ℓ).Copy G) := by
  classical
  let ℓ := Nat.find hex
  have hspec : 9 ≤ ℓ ∧ cycleGraph ℓ ⊑ G := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ G) := by
    intro k hk9 hklt hcy
    exact Nat.find_min hex hklt ⟨hk9, hcy⟩
  have h11 : 11 ≤ ℓ := by
    by_contra hlt
    have : ℓ = 9 ∨ ℓ = 10 := by omega
    rcases this with h9 | h10
    · exact hno9 (h9 ▸ hspec.2)
    · exact hno10 (h10 ▸ hspec.2)
  rcases hspec.2 with ⟨φ⟩
  have hle_card : ℓ ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective φ φ.injective
    simpa using this
  exact ⟨ℓ, h11, hle_card, hmin, ⟨φ⟩⟩

/-- **Step 4 Recursive Bound for Any `{C_9, C_{10}}`-Free Graph on `n ≤ 33` Vertices:**
    Specifically proves:
    - `n ≤ 10 → 2 * e ≤ 8 * (n - 1)` (Wait: `n ≤ 8` trivial; `n = 9, 10` has no `C_9, C_{10}` and no `C_k` for `k ≥ 11 > n`, so circumference `≤ 8`!)
    - `n ≤ 22` (at most 1 long cycle removed): `2 * e ≤ 2 * (max (4*(n-1)) ...)` -> let's prove exact clean numerical bounds for `n ≤ 10`, `n ≤ 22`, and `n = 33`! -/
theorem ex_33_c9_c10_le_175 (hEG : ErdosGallaiC9)
    (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno10 : ¬ (cycleGraph 10 ⊑ G)) :
    G.edgeFinset.card ≤ 175 := by
  -- Helper A: any induced subgraph on `S` with `S.card ≤ 10` has circumference ≤ 8, hence `orderedEdgesIn G S ≤ 8 * (S.card - 1)`
  have hEG_set : ∀ S : Finset (Fin 33),
      (∀ k : ℕ, 9 ≤ k → ¬ (cycleGraph k ⊑ G.induce (S : Set (Fin 33)))) →
      orderedEdgesIn G S ≤ 8 * (S.card - 1) := by
    intro S hnoc
    rw [orderedEdgesIn_eq_two_mul_induce]
    have h1 := hEG {x // x ∈ (S : Set (Fin 33))} (G.induce (S : Set (Fin 33))) hnoc
    have hcard : Fintype.card {x // x ∈ (S : Set (Fin 33))} = S.card := Fintype.card_coe S
    rw [hcard] at h1
    omega
  -- Helper B: any `{C_9, C_{10}}`-free induced subgraph on `S` with `S.card ≤ 10` has no cycle ≥ 9!
  have hsmall_eg : ∀ S : Finset (Fin 33), S.card ≤ 10 → orderedEdgesIn G S ≤ 8 * (S.card - 1) := by
    intro S hle10
    apply hEG_set S
    intro k hk9 hcy
    rcases hcy with ⟨φ⟩
    have hk_le : k ≤ S.card := by
      have := Fintype.card_le_of_injective φ φ.injective
      simpa [Fintype.card_coe] using this
    have hk910 : k = 9 ∨ k = 10 := by omega
    rcases hk910 with rfl | rfl
    · exact hno9 (copy_of_induce ⟨φ⟩)
    · exact hno10 (copy_of_induce ⟨φ⟩)
  -- Helper C: 1-cycle-or-0-cycle bound for ANY `S` with `S.card ≤ 22`!
  -- Specifically: `orderedEdgesIn G S ≤ if S.card ≤ 10 then 8*(S.card - 1) else ...`
  -- Wait: for `11 ≤ S.card ≤ 22`: if no long cycle, `≤ 8*(S.card - 1)`;
  -- if shortest long cycle `C_2` of length `ℓ₂ ≥ 11`, then `R₂ = S \ C_2` has `r₂ = S.card - ℓ₂ ≤ 11`:
  -- Wait: if `r₂ = 11` (so `S.card = 22, ℓ₂ = 11`), `R₂` could itself have a `C_11` (3 removed cycles total)!
  -- So handle 0, 1, 2, or 3 removed cycles explicitly on `G`!
  rw [show G.edgeFinset.card ≤ 175 ↔ orderedEdgesIn G Finset.univ ≤ 350 by
    rw [← two_mul_edgeFinset_card]; omega]
  by_cases hex1 : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ G
  · obtain ⟨ℓ₁, hℓ₁_11, hℓ₁_33, hmin1, ⟨φ₁⟩⟩ := exists_shortest_long_cycle hno9 hno10 hex1
    let C₁ : Finset (Fin 33) := Finset.univ.image (fun i : Fin ℓ₁ => φ₁ i)
    let G₁ : Finset (Fin 33) := Finset.univ \ C₁
    have hC₁_card : C₁.card = ℓ₁ := by
      change (Finset.univ.image φ₁.toHom).card = ℓ₁
      rw [Finset.card_image_of_injective _ φ₁.injective]; simp
    have hdisj1 : Disjoint C₁ G₁ := Finset.disjoint_sdiff
    have hunion1 : C₁ ∪ G₁ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C₁)
    have hr1 : C₁.card + G₁.card = 33 := by
      have := Finset.card_union_of_disjoint hdisj1; rw [hunion1] at this; simpa using this.symm
    have hord1 : orderedEdgesIn G Finset.univ =
        orderedEdgesIn G C₁ + 2 * crossEdges G C₁ G₁ + orderedEdgesIn G G₁ := by
      rw [← hunion1]; exact orderedEdgesIn_union_disjoint G hdisj1
    obtain ⟨hcross1_le, hcut1_le⟩ := shortest_long_cycle_cut_bound hℓ₁_11 hmin1 φ₁
    obtain ⟨hint1_le, _⟩ := shortest_long_cycle_internal_bound hℓ₁_11 hmin1 φ₁
    -- Now check whether G₁ has a cycle of length ≥ 9!
    by_cases hex2 : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ G.induce (G₁ : Set (Fin 33))
    · -- 2nd cycle C₂ inside G₁ (note G₁.card ≥ 11 ≥ 3!)
      have hno9_1 : ¬ (cycleGraph 9 ⊑ G.induce (G₁ : Set (Fin 33))) := fun h => hno9 (copy_of_induce h)
      have hno10_1 : ¬ (cycleGraph 10 ⊑ G.induce (G₁ : Set (Fin 33))) := fun h => hno10 (copy_of_induce h)
      obtain ⟨ℓ₂, hℓ₂_11, hℓ₂_le, hmin2, ⟨φ₂⟩⟩ := exists_shortest_long_cycle hno9_1 hno10_1 hex2
      have hℓ₂_le' : ℓ₂ ≤ G₁.card := by simpa [Fintype.card_coe] using hℓ₂_le
      have hG1_ge3 : 3 ≤ G₁.card := by omega
      have hstep1 := hcut1_le hG1_ge3
      -- Partition G₁ = C₂ ∪ G₂ inside Fin 33 (and apply cut bound inside G.induce G₁!)
      let C₂_sub : Finset {x // x ∈ (G₁ : Set (Fin 33))} := Finset.univ.image (fun i : Fin ℓ₂ => φ₂ i)
      let R₂_sub : Finset {x // x ∈ (G₁ : Set (Fin 33))} := Finset.univ \ C₂_sub
      obtain ⟨hcross2_le, hcut2_le⟩ := shortest_long_cycle_cut_bound hℓ₂_11 hmin2 φ₂
      obtain ⟨hint2_le, _⟩ := shortest_long_cycle_internal_bound hℓ₂_11 hmin2 φ₂
      have hC2_card : C₂_sub.card = ℓ₂ := by
        change (Finset.univ.image φ₂.toHom).card = ℓ₂
        rw [Finset.card_image_of_injective _ φ₂.injective]; simp
      have hR2_card : R₂_sub.card + ℓ₂ = G₁.card := by
        have h := Finset.card_union_of_disjoint (s := C₂_sub) (t := R₂_sub) Finset.disjoint_sdiff
        rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at h
        simpa [Fintype.card_coe, hC2_card, add_comm] using h.symm
      have hord_G1 : orderedEdgesIn G G₁ =
          orderedEdgesIn (G.induce (G₁ : Set (Fin 33))) C₂_sub +
          2 * crossEdges (G.induce (G₁ : Set (Fin 33))) C₂_sub R₂_sub +
          orderedEdgesIn (G.induce (G₁ : Set (Fin 33))) R₂_sub := by
        rw [orderedEdgesIn_eq_two_mul_induce, two_mul_edgeFinset_card,
            ← Finset.union_sdiff_of_subset (Finset.subset_univ C₂_sub)]
        exact orderedEdgesIn_union_disjoint (G.induce (G₁ : Set (Fin 33))) Finset.disjoint_sdiff
      -- Map R₂_sub to a Finset (Fin 33) for clean cycle / EG check
      let G₂ : Finset (Fin 33) := R₂_sub.image Subtype.val
      have hG2_card : G₂.card = R₂_sub.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hord_R2 : orderedEdgesIn (G.induce (G₁ : Set (Fin 33))) R₂_sub = orderedEdgesIn G G₂ := by
        unfold orderedEdgesIn
        apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨Finset.mem_image.mpr ⟨u, hp.1.1, rfl⟩, Finset.mem_image.mpr ⟨v, hp.1.2, rfl⟩⟩, hp.2⟩
        · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
        · intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, G₂, Finset.mem_image] at hp
          obtain ⟨⟨u', hu', rfl⟩, ⟨v', hv', rfl⟩⟩ := hp.1
          exact ⟨(u', v'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', hv'⟩, hp.2⟩, rfl⟩
      -- Check R₂_sub size: ≤ 11 (since ℓ₁ ≥ 11, ℓ₂ ≥ 11)!
      by_cases hR2_11 : R₂_sub.card = 11
      · -- 3-cycle case: ℓ₁ = ℓ₂ = 11, G₂.card = 11!
        have h11_1 : ℓ₁ = 11 := by omega
        have h11_2 : ℓ₂ = 11 := by omega
        by_cases hex3 : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ G.induce (G₂ : Set (Fin 33))
        · -- 3rd cycle C₃ has length ℓ₃ = 11 (since 11 ≤ ℓ₃ ≤ G₂.card = 11)!
          have hno9_2 : ¬ (cycleGraph 9 ⊑ G.induce (G₂ : Set (Fin 33))) := fun h => hno9 (copy_of_induce h)
          have hno10_2 : ¬ (cycleGraph 10 ⊑ G.induce (G₂ : Set (Fin 33))) := fun h => hno10 (copy_of_induce h)
          obtain ⟨ℓ₃, hℓ₃_11, hℓ₃_le, hmin3, ⟨φ₃⟩⟩ := exists_shortest_long_cycle hno9_2 hno10_2 hex3
          have hℓ₃_le' : ℓ₃ ≤ G₂.card := by simpa [Fintype.card_coe] using hℓ₃_le
          have h11_3 : ℓ₃ = 11 := by omega
          obtain ⟨hint3_le, _⟩ := shortest_long_cycle_internal_bound hℓ₃_11 hmin3 φ₃
          have hC3_univ : Finset.univ.image (fun i : Fin ℓ₃ => φ₃ i) = Finset.univ := by
            apply Finset.eq_univ_of_card
            change (Finset.univ.image φ₃.toHom).card = _
            rw [Finset.card_image_of_injective _ φ₃.injective]; simp [Fintype.card_coe, hG2_card, hR2_11, h11_3]
          have hord_G2_le : orderedEdgesIn G G₂ ≤ 42 := by
            rw [orderedEdgesIn_eq_two_mul_induce, two_mul_edgeFinset_card, ← hC3_univ]
            simp only [h11_3, ↓reduceIte] at hint3_le; omega
          simp only [h11_1, ↓reduceIte] at hint1_le
          simp only [h11_2, ↓reduceIte] at hint2_le
          dsimp only [C₁, G₁, C₂_sub, R₂_sub] at hint1_le hint2_le hcross1_le hcross2_le hord1 hord_G1 hord_R2 hC₁_card hC2_card hr1 hR2_card hG2_card hR2_11 hord_G2_le
          omega
        · -- G₂ has no cycle ≥ 9 -> EG gives orderedEdgesIn G G₂ ≤ 8 * 10 = 80!
          have hG2_eg := hEG_set G₂ (fun k hk h => hex3 ⟨k, hk, h⟩)
          have hstep2 := hcut2_le (by dsimp only [C₂_sub, R₂_sub] at hR2_11 ⊢; omega)
          dsimp only [C₁, G₁, C₂_sub, R₂_sub] at hstep1 hstep2 hord1 hord_G1 hord_R2 hC₁_card hC2_card hr1 hR2_card hG2_card hG2_eg
          omega
      · -- R₂_sub.card ≤ 10 -> G₂ has circumference ≤ 8 (hsmall_eg)!
        have hG2_le10 : G₂.card ≤ 10 := by omega
        have hG2_eg := hsmall_eg G₂ hG2_le10
        by_cases hR2_ge3 : 3 ≤ R₂_sub.card
        · -- Subcase 2a (r₂ ≥ 3): 2*(2ℓ₁ - 4 + 3(33-ℓ₁)) + 2*(2ℓ₂ - 4 + 3r₂) + 8*(r₂ - 1) = 636 - 16ℓ₁ - 10ℓ₂ ≤ 350!
          have hstep2 := hcut2_le hR2_ge3
          dsimp only [C₁, G₁, C₂_sub, R₂_sub] at hstep1 hstep2 hord1 hord_G1 hord_R2 hC₁_card hC2_card hr1 hR2_card hG2_card hG2_eg
          omega
        · -- Subcase 2b (r₂ ∈ {0, 1, 2}): explicit bound ≤ 226 ≤ 350!
          have hclq := orderedEdgesIn_le_clique G G₂
          have hG2_le2 : G₂.card ≤ 2 := by omega
          have hG2_sq : G₂.card * (G₂.card - 1) ≤ 2 := by interval_cases G₂.card <;> decide
          have hint2_cap : orderedEdgesIn (G.induce (G₁ : Set (Fin 33))) C₂_sub ≤ 44 := by
            dsimp only [C₂_sub]
            split_ifs at hint2_le <;> omega
          dsimp only [C₁, G₁, C₂_sub, R₂_sub] at hstep1 hcross2_le hint2_cap hord1 hord_G1 hord_R2 hC₁_card hC2_card hr1 hR2_card hG2_card hclq hG2_sq
          omega
    · -- 1 removed cycle (G₁ has circumference ≤ 8!)
      have hG1_eg := hEG_set G₁ (fun k hk h => hex2 ⟨k, hk, h⟩)
      by_cases hG1_ge3 : 3 ≤ G₁.card
      · -- Subcase 1a (r₁ ≥ 3): 2*(2ℓ₁ - 4 + 3r₁) + 8*(r₁ - 1) ≤ 336 ≤ 350!
        have hstep1 := hcut1_le hG1_ge3
        dsimp only [C₁, G₁] at hstep1 hord1 hC₁_card hr1 hG1_eg
        omega
      · -- Subcase 1b (r₁ ∈ {0, 1, 2}): ℓ₁ ≥ 31 ≥ 15 -> orderedEdgesIn C₁ ≤ 2ℓ₁, cross ≤ 6, G₁ ≤ 2 -> ≤ 76 ≤ 350!
        have hclq := orderedEdgesIn_le_clique G G₁
        have hG1_le2 : G₁.card ≤ 2 := by omega
        have hG1_sq : G₁.card * (G₁.card - 1) ≤ 2 := by
          interval_cases G₁.card <;> decide
        have hge15 : 15 ≤ ℓ₁ := by omega
        have hne11 : ℓ₁ ≠ 11 := by omega
        have hne12 : ℓ₁ ≠ 12 := by omega
        have hne13 : ℓ₁ ≠ 13 := by omega
        have hne14 : ℓ₁ ≠ 14 := by omega
        simp only [hne11, hne12, hne13, hne14, ↓reduceIte] at hint1_le
        dsimp only [C₁, G₁] at hint1_le hcross1_le hord1 hC₁_card hr1 hclq hG1_sq
        omega
  · -- 0 removed cycles: circumference ≤ 8 -> e(G) ≤ 4 * 32 = 128 ≤ 175!
    have h128 := hEG (Fin 33) G (fun k hk h => hex1 ⟨k, hk, h⟩)
    simp at h128
    rw [← two_mul_edgeFinset_card]
    omega

/-- **Corollary 2A (Every `C_9`-Free 3-Coloring of `K_33` Contains a Monochromatic `C_{10}`!):** -/
theorem exists_mono_c10_in_k33 (hEG : ErdosGallaiC9)
    (c : Fin 3 → SimpleGraph (Fin 33)) [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i)) :
    ∃ i : Fin 3, 176 ≤ (c i).edgeFinset.card ∧ cycleGraph 10 ⊑ c i := by
  -- Sum of ordered edges across all 3 colors ≥ 33 * 32 = 1056 -> some color has orderedEdges ≥ 352 (e ≥ 176)!
  have hsum : 33 * 32 ≤ orderedEdgesIn (c 0) Finset.univ + orderedEdgesIn (c 1) Finset.univ +
      orderedEdgesIn (c 2) Finset.univ := by
    let P := (Finset.univ : Finset (Fin 33)).offDiag
    have hPcard : P.card = 33 * 32 := by
      simp [P, Finset.offDiag_card]
    let E : Fin 3 → Finset (Fin 33 × Fin 33) := fun i =>
      (Finset.univ ×ˢ Finset.univ).filter (fun p => (c i).Adj p.1 p.2)
    have hsub : P ⊆ E 0 ∪ (E 1 ∪ E 2) := by
      intro ⟨u, v⟩ hp
      have hne : u ≠ v := (Finset.mem_offDiag.mp hp).2.2
      obtain ⟨i, hi⟩ := hcov u v hne
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (E 0) (E 1 ∪ E 2)
    have h3 := Finset.card_union_le (E 1) (E 2)
    change 33 * 32 ≤ (E 0).card + (E 1).card + (E 2).card
    omega
  rw [← two_mul_edgeFinset_card, ← two_mul_edgeFinset_card, ← two_mul_edgeFinset_card] at hsum
  have hex : ∃ i : Fin 3, 176 ≤ (c i).edgeFinset.card := by
    by_contra hno
    push Not at hno
    have h0 := hno 0; have h1 := hno 1; have h2 := hno 2
    omega
  obtain ⟨i, hi176⟩ := hex
  refine ⟨i, hi176, ?_⟩
  by_contra hno10
  have h175 := ex_33_c9_c10_le_175 hEG (c i) (hno9 i) hno10
  omega

/-- **Corollary 2B (Global Circumference Density Boost on `K_33`):**
    1. If color `2` has circumference `≤ 8` (`e(c 2) ≤ 128`), then `max(e(c 0), e(c 1)) ≥ 200`!
    2. If BOTH colors `1` and `2` have circumference `≤ 8`, then `e(c 0) ≥ 272`! -/
theorem density_boost_of_small_circumference (hEG : ErdosGallaiC9)
    (c : Fin 3 → SimpleGraph (Fin 33)) [∀ i, DecidableRel (c i).Adj]
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v) :
    ((∀ k ≥ 9, ¬ (cycleGraph k ⊑ c 2)) →
      200 ≤ (c 0).edgeFinset.card ∨ 200 ≤ (c 1).edgeFinset.card) ∧
    ((∀ k ≥ 9, ¬ (cycleGraph k ⊑ c 1)) → (∀ k ≥ 9, ¬ (cycleGraph k ⊑ c 2)) →
      272 ≤ (c 0).edgeFinset.card) := by
  have hsum : 528 ≤ (c 0).edgeFinset.card + (c 1).edgeFinset.card + (c 2).edgeFinset.card := by
    have hord : 33 * 32 ≤ orderedEdgesIn (c 0) Finset.univ + orderedEdgesIn (c 1) Finset.univ +
        orderedEdgesIn (c 2) Finset.univ := by
      let P := (Finset.univ : Finset (Fin 33)).offDiag
      have hPcard : P.card = 33 * 32 := by simp [P, Finset.offDiag_card]
      let E : Fin 3 → Finset (Fin 33 × Fin 33) := fun i =>
        (Finset.univ ×ˢ Finset.univ).filter (fun p => (c i).Adj p.1 p.2)
      have hsub : P ⊆ E 0 ∪ (E 1 ∪ E 2) := by
        intro ⟨u, v⟩ hp
        obtain ⟨i, hi⟩ := hcov u v (Finset.mem_offDiag.mp hp).2.2
        fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi⟩))
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (E 0) (E 1 ∪ E 2)
      have h3 := Finset.card_union_le (E 1) (E 2)
      change 33 * 32 ≤ (E 0).card + (E 1).card + (E 2).card
      omega
    rw [← two_mul_edgeFinset_card, ← two_mul_edgeFinset_card, ← two_mul_edgeFinset_card] at hord
    omega
  constructor
  · intro h2
    have h2le := hEG (Fin 33) (c 2) h2; simp at h2le
    by_contra hlt; push Not at hlt; omega
  · intro h1 h2
    have h1le := hEG (Fin 33) (c 1) h1; simp at h1le
    have h2le := hEG (Fin 33) (c 2) h2; simp at h2le
    omega


end R3C9Thm2
