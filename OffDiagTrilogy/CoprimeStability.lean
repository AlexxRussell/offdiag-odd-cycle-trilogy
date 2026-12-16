module

public import Mathlib
public import OffDiagTrilogy.UniversalStability3k1

@[expose] public section

/-!
# Coprime Off-Diagonal Two-Color Stability for Odd Cycles

Builds directly on the unconditionally certified infinite-family sharp stability theorem
`C11Stability.universal_stability` (`m₀(k) = 3k + 1` for all `k ≥ 3`).

## Main Theorems

1. `CoprimeStability.coprime_no_long_cycle`:
   If `a ≥ 3`, `1 ≤ b < a`, `Nat.Coprime (2*a + 1) (2*b)`, and a two-coloring `(R, B)` of `K_W`
   avoids red `C_{2a+1}` and blue `C_{2b+1}`, then blue also avoids `C_{2a+1}`.
   (Proof: any blue `C_{2a+1}` forces every step-`2b` chord to be red, else a blue `C_{2b+1}`
   closes; by `gcd(2a+1, 2b) = 1`, those red chords form a spanning red `C_{2a+1}`, contradiction.)

2. `CoprimeStability.coprime_offdiag_stability`:
   Under the same hypotheses with `3*a + 1 ≤ |W|`, there is a bipartition `P ⊔ Q = W` with
   `Q.card ≤ P.card ≤ 2*a` such that either `R` is bipartite across `(P, Q)` with at most a
   blue cross-star (`Side R B P Q`), or `B` is bipartite across `(P, Q)` with at most a red
   cross-star (`Side B R P Q`).

3. `CoprimeStability.coprime_offdiag_ramsey_upper`:
   Free corollary: `R(C_{2a+1}, C_{2b+1}) ≤ 4*a + 1` whenever `a ≥ 3`, `1 ≤ b < a`, and
   `Nat.Coprime (2*a + 1) (2*b)`.

4. `CoprimeStability.coprime_offdiag_unique_bipartite`:
   Strengthening: whenever `max (3*a + 1) (4*b + 1) ≤ |W|`, the red-bipartite case is impossible
   (since its parts are `B`-cliques of size `≤ 2*b`), so `B` is **uniquely** forced to be
   bipartite (`Side B R P Q`).

5. `CoprimeStability.coprime_offdiag_raw`:
   Completely definition-free raw `Fin m → Fin m → Bool` formulation.
-/

namespace CoprimeStability

open SimpleGraph
open C11Stability

section Core

/-- Every clique of order `≥ 2*b + 1` contains a copy of `cycleGraph (2*b + 1)` for `b ≥ 1`. -/
private theorem clique_card_le_two_mul {W : Type} [Fintype W] [DecidableEq W]
    {b : ℕ} (hb : 1 ≤ b) {G : SimpleGraph W} {P : Finset W}
    (hG : ¬ (cycleGraph (2 * b + 1) ⊑ G))
    (hp : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) : P.card ≤ 2 * b := by
  by_contra! h
  have hle : 2 * b + 1 ≤ P.card := h
  obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hle
  let e : Fin (2 * b + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let f : ℕ → W := fun i =>
    if hi : i < 2 * b + 1 then (e ⟨i, hi⟩).1 else (e ⟨0, by omega⟩).1
  apply hG
  apply C11Stability.cycle_nat (by omega) f
  · intro i j hi hj hEq
    simp only [f, hi, hj, dite_true] at hEq
    have heq' : e ⟨i, hi⟩ = e ⟨j, hj⟩ := Subtype.ext hEq
    exact congrArg Fin.val (e.injective heq')
  · intro i hi
    have hi0 : i < 2 * b + 1 := by omega
    simp only [f, hi0, hi, dite_true]
    apply hp _ (hSP (e ⟨i, hi0⟩).2) _ (hSP (e ⟨i + 1, hi⟩).2)
    intro hEq
    have heq' : e ⟨i, hi0⟩ = e ⟨i + 1, hi⟩ := Subtype.ext hEq
    have hval := congrArg Fin.val (e.injective heq')
    dsimp at hval
    omega
  · have hlast : 2 * b + 1 - 1 < 2 * b + 1 := by omega
    have hzero : 0 < 2 * b + 1 := by omega
    simp only [f, hlast, hzero, dite_true]
    apply hp _ (hSP (e ⟨2 * b + 1 - 1, hlast⟩).2) _ (hSP (e ⟨0, hzero⟩).2)
    intro hEq
    have heq' : e ⟨2 * b + 1 - 1, hlast⟩ = e ⟨0, hzero⟩ := Subtype.ext hEq
    have hval := congrArg Fin.val (e.injective heq')
    dsimp at hval
    omega

/-- Helper: adjacency of consecutive residue classes in `cycleGraph L` for `L ≥ 3`. -/
private lemma cycleGraph_adj_step {L : ℕ} (hL : 3 ≤ L) (x : ℕ) :
    (cycleGraph L).Adj ⟨x % L, Nat.mod_lt _ (by omega)⟩
      ⟨(x + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add']
  apply Fin.ext
  rw [Fin.val_add, show (1 : Fin (m + 2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
  simp [Nat.add_mod]

/-- Helper: `(i + s) % L = (i + t) % L` with `s, t < L` implies `s = t`. -/
private lemma eq_of_add_mod_eq {L i s t : ℕ} (hs : s < L) (ht : t < L)
    (h : (i + s) % L = (i + t) % L) : s = t := by
  rcases le_total s t with hst | hts
  · have hdvd : L ∣ (i + t) - (i + s) := (Nat.modEq_iff_dvd' (by omega)).mp h
    have heq : (i + t) - (i + s) = t - s := by omega
    rw [heq] at hdvd
    have h0 : t - s = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hdvd : L ∣ (i + s) - (i + t) := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
    have heq : (i + s) - (i + t) = s - t := by omega
    rw [heq] at hdvd
    have h0 : s - t = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- Helper: `(k * s) % L = (k * t) % L` with `Nat.Coprime L k` and `s, t < L` implies `s = t`. -/
private lemma eq_of_coprime_mul_mod_eq {L k s t : ℕ} (hcop : Nat.Coprime L k)
    (hs : s < L) (ht : t < L) (h : (k * s) % L = (k * t) % L) : s = t := by
  rcases le_total s t with hst | hts
  · have hdvd : L ∣ k * (t - s) := by
      have h1 : k * s ≤ k * t := Nat.mul_le_mul_left k hst
      rw [Nat.mul_sub_left_distrib]
      exact (Nat.modEq_iff_dvd' h1).mp h
    have hdvd' : L ∣ (t - s) := hcop.dvd_of_dvd_mul_left hdvd
    have hlt : t - s < L := by omega
    have h0 : t - s = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega
  · have hdvd : L ∣ k * (s - t) := by
      have h1 : k * t ≤ k * s := Nat.mul_le_mul_left k hts
      rw [Nat.mul_sub_left_distrib]
      exact (Nat.modEq_iff_dvd' h1).mp h.symm
    have hdvd' : L ∣ (s - t) := hcop.dvd_of_dvd_mul_left hdvd
    have hlt : s - t < L := by omega
    have h0 : s - t = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega

/-- **Core Coprime Chord-Cycle Lemma:**
If `a ≥ 3`, `1 ≤ b < a`, and `gcd(2a + 1, 2b) = 1`, then in any edge-covering `(R, B)` of `K_W`
avoiding red `C_{2a+1}` and blue `C_{2b+1}`, blue cannot contain `C_{2a+1}` either. -/
theorem coprime_no_long_cycle {W : Type} {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime (2 * a + 1) (2 * b))
    (R B : SimpleGraph W)
    (hcov : ∀ u v : W, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hR : ¬ (cycleGraph (2 * a + 1) ⊑ R))
    (hB : ¬ (cycleGraph (2 * b + 1) ⊑ B)) :
    ¬ (cycleGraph (2 * a + 1) ⊑ B) := by
  intro hBlueLong
  set L := 2 * a + 1 with hL_def
  have hL3 : 3 ≤ L := by omega
  have hLpos : 0 < L := by omega
  obtain ⟨⟨⟨v, hadj⟩, hinj⟩⟩ := hBlueLong
  -- Step 1: Every step-(2b) chord `v(i % L) -- v((i + 2b) % L)` must be Red.
  have hChordRed : ∀ i : ℕ,
      R.Adj (v ⟨i % L, Nat.mod_lt _ hLpos⟩) (v ⟨(i + 2 * b) % L, Nat.mod_lt _ hLpos⟩) := by
    intro i
    have hne_idx : (⟨i % L, Nat.mod_lt _ hLpos⟩ : Fin L) ≠
        ⟨(i + 2 * b) % L, Nat.mod_lt _ hLpos⟩ := by
      intro heq
      have hmod : (i + 0) % L = (i + 2 * b) % L := by simpa using congrArg Fin.val heq
      have h0 : 0 = 2 * b := eq_of_add_mod_eq (by omega) (by omega) hmod
      omega
    have hne : v ⟨i % L, Nat.mod_lt _ hLpos⟩ ≠ v ⟨(i + 2 * b) % L, Nat.mod_lt _ hLpos⟩ :=
      fun heq => hne_idx (hinj heq)
    rcases hcov _ _ hne with hred | hblue
    · exact hred
    · exfalso
      apply hB
      let g : ℕ → W := fun t => v ⟨(i + t) % L, Nat.mod_lt _ hLpos⟩
      apply C11Stability.cycle_nat (by omega) g
      · intro s t hs ht hEq
        have hidx := congrArg Fin.val (hinj hEq)
        exact eq_of_add_mod_eq (by omega) (by omega) hidx
      · intro t ht
        change B.Adj (v ⟨(i + t) % L, Nat.mod_lt _ hLpos⟩)
          (v ⟨(i + (t + 1)) % L, Nat.mod_lt _ hLpos⟩)
        have hstep := cycleGraph_adj_step hL3 (i + t)
        simpa [Nat.add_assoc] using hadj hstep
      · change B.Adj (v ⟨(i + (2 * b + 1 - 1)) % L, Nat.mod_lt _ hLpos⟩)
          (v ⟨(i + 0) % L, Nat.mod_lt _ hLpos⟩)
        have h1 : 2 * b + 1 - 1 = 2 * b := by omega
        rw [h1, Nat.add_zero]
        exact hblue.symm
  -- Step 2: By coprimality, the step-(2b) red chords form a spanning red `C_L`.
  apply hR
  let f : ℕ → W := fun t => v ⟨(2 * b * t) % L, Nat.mod_lt _ hLpos⟩
  apply C11Stability.cycle_nat (by omega) f
  · intro s t hs ht hEq
    have hidx := congrArg Fin.val (hinj hEq)
    exact eq_of_coprime_mul_mod_eq hcop hs ht hidx
  · intro t ht
    change R.Adj (v ⟨(2 * b * t) % L, Nat.mod_lt _ hLpos⟩)
      (v ⟨(2 * b * (t + 1)) % L, Nat.mod_lt _ hLpos⟩)
    have hmul : 2 * b * (t + 1) = 2 * b * t + 2 * b := by ring
    rw [hmul]
    exact hChordRed (2 * b * t)
  · change R.Adj (v ⟨(2 * b * (L - 1)) % L, Nat.mod_lt _ hLpos⟩)
      (v ⟨(2 * b * 0) % L, Nat.mod_lt _ hLpos⟩)
    have hclose : (2 * b * (L - 1) + 2 * b) % L = (2 * b * 0) % L := by
      have h1 : 2 * b * (L - 1) + 2 * b = 2 * b * L := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [h1, Nat.mul_zero, Nat.mul_mod_left, Nat.zero_mod]
    have hred := hChordRed (2 * b * (L - 1))
    convert hred using 2
    exact Fin.ext hclose.symm

/-- **Coprime Off-Diagonal Two-Color Stability Theorem:**
For `a ≥ 3`, `1 ≤ b < a`, `gcd(2a + 1, 2b) = 1`, and `|W| ≥ 3a + 1`, every two-coloring `(R, B)`
of `K_W` avoiding red `C_{2a+1}` and blue `C_{2b+1}` has a bipartite color with both parts of
order at most `2a` (and at most a star of cross-edges in the opposite color). -/
theorem coprime_offdiag_stability {W : Type} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime (2 * a + 1) (2 * b))
    (R B : SimpleGraph W)
    (hn : 3 * a + 1 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisj : ∀ u v : W, ¬ (R.Adj u v ∧ B.Adj u v))
    (hR : ¬ (cycleGraph (2 * a + 1) ⊑ R))
    (hB : ¬ (cycleGraph (2 * b + 1) ⊑ B)) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧
      P.card ≤ 2 * a ∧ (Side R B P Q ∨ Side B R P Q) := by
  have hBlong : ¬ (cycleGraph (2 * a + 1) ⊑ B) :=
    coprime_no_long_cycle ha hb hba hcop R B hcov hR hB
  exact C11Stability.universal_stability a ha W R B hn hcov hdisj hR hBlong

/-- **Free Off-Diagonal Ramsey Upper Bound Corollary (`R(C_{2a+1}, C_{2b+1}) ≤ 4a + 1`):** -/
theorem coprime_offdiag_ramsey_upper {W : Type} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime (2 * a + 1) (2 * b))
    (R B : SimpleGraph W)
    (hn : 4 * a + 1 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisj : ∀ u v : W, ¬ (R.Adj u v ∧ B.Adj u v))
    (hR : ¬ (cycleGraph (2 * a + 1) ⊑ R))
    (hB : ¬ (cycleGraph (2 * b + 1) ⊑ B)) : False := by
  obtain ⟨P, Q, hd, hu, hqp, hp, _⟩ :=
    coprime_offdiag_stability ha hb hba hcop R B (by omega) hcov hdisj hR hB
  have hcard := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ] at hcard
  omega

/-- **Strengthening (Unique Bipartite Color Above `4b`):**
Whenever `max (3a + 1) (4b + 1) ≤ |W|`, Red cannot be bipartite (its parts would be Blue cliques
of order `≤ 2b`), so **Blue is uniquely forced to be bipartite** (`Side B R P Q`). -/
theorem coprime_offdiag_unique_bipartite {W : Type} [Fintype W] [DecidableEq W]
    {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime (2 * a + 1) (2 * b))
    (R B : SimpleGraph W)
    (hn : 3 * a + 1 ≤ Fintype.card W)
    (hnb : 4 * b + 1 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisj : ∀ u v : W, ¬ (R.Adj u v ∧ B.Adj u v))
    (hR : ¬ (cycleGraph (2 * a + 1) ⊑ R))
    (hB : ¬ (cycleGraph (2 * b + 1) ⊑ B)) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧
      P.card ≤ 2 * a ∧ Side B R P Q := by
  obtain ⟨P, Q, hd, hu, hqp, hp, hside⟩ :=
    coprime_offdiag_stability ha hb hba hcop R B hn hcov hdisj hR hB
  rcases hside with hRB | hBR
  · exfalso
    have hPb : P.card ≤ 2 * b := clique_card_le_two_mul hb hB hRB.2.2.1
    have hQb : Q.card ≤ 2 * b := clique_card_le_two_mul hb hB hRB.2.2.2.1
    have hcard := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ] at hcard
    omega
  · exact ⟨P, Q, hd, hu, hqp, hp, hBR⟩

/-- **Definition-Free Raw Formulation (`Fin m → Fin m → Bool`):**
For every symmetric coloring `c : Fin m → Fin m → Bool` with `m ≥ 3a + 1`, `a ≥ 3`, `1 ≤ b < a`,
`gcd(2a + 1, 2b) = 1`, if there is no `true`-colored simple `(2a+1)`-cycle and no `false`-colored
simple `(2b+1)`-cycle, then there is a 2-partition `P ⊔ Q = Fin m` with `|P|, |Q| ≤ 2a` on which
either `true` or `false` is bipartite. -/
theorem coprime_offdiag_raw {m a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime (2 * a + 1) (2 * b)) (hm : 3 * a + 1 ≤ m)
    (c : Fin m → Fin m → Bool) (hsym : ∀ x y, c x y = c y x)
    (hNoRed : ¬ ∃ f : Fin (2 * a + 1) → Fin m, Function.Injective f ∧
        ∀ i : Fin (2 * a + 1), c (f i) (f (i + 1)) = true)
    (hNoBlue : ¬ ∃ f : Fin (2 * b + 1) → Fin m, Function.Injective f ∧
        ∀ i : Fin (2 * b + 1), c (f i) (f (i + 1)) = false) :
    ∃ P Q : Finset (Fin m), Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      P.card ≤ 2 * a ∧ Q.card ≤ 2 * a ∧
      ((∀ u ∈ P, ∀ v ∈ P, u ≠ v → c u v = false) ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → c u v = false) ∨
       (∀ u ∈ P, ∀ v ∈ P, u ≠ v → c u v = true)  ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → c u v = true)) := by
  let R : SimpleGraph (Fin m) :=
    { Adj := fun x y => x ≠ y ∧ c x y = true
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let B : SimpleGraph (Fin m) :=
    { Adj := fun x y => x ≠ y ∧ c x y = false
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcov : ∀ u v : Fin m, u ≠ v → R.Adj u v ∨ B.Adj u v := by
    intro u v hne
    cases hc : c u v
    · exact Or.inr ⟨hne, hc⟩
    · exact Or.inl ⟨hne, hc⟩
  have hdisj : ∀ u v : Fin m, ¬ (R.Adj u v ∧ B.Adj u v) := by
    intro u v ⟨⟨_, hr⟩, ⟨_, hb'⟩⟩
    rw [hr] at hb'; exact Bool.noConfusion hb'
  have hAdjStep : ∀ (k : ℕ) (hk : 2 ≤ k) (i : Fin (k + 1)), (cycleGraph (k + 1)).Adj i (i + 1) := by
    intro k hk i
    have hstep := cycleGraph_adj_step (show 3 ≤ k + 1 by omega) i.val
    have hi1 : (⟨i.val % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hi2 : (⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i + 1 := by
      apply Fin.ext
      rw [Fin.val_add, show (1 : Fin (k + 1)).val = 1 from Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
    rw [hi1, hi2] at hstep
    exact hstep
  have hR : ¬ (cycleGraph (2 * a + 1) ⊑ R) := by
    rintro ⟨⟨⟨f, hadj⟩, hinj⟩⟩
    apply hNoRed
    exact ⟨f, hinj, fun i => (hadj (hAdjStep (2 * a) (by omega) i)).2⟩
  have hB : ¬ (cycleGraph (2 * b + 1) ⊑ B) := by
    rintro ⟨⟨⟨f, hadj⟩, hinj⟩⟩
    apply hNoBlue
    exact ⟨f, hinj, fun i => (hadj (hAdjStep (2 * b) (by omega) i)).2⟩
  obtain ⟨P, Q, hd, hu, hqp, hp, hside⟩ :=
    coprime_offdiag_stability ha hb hba hcop R B (by simpa using hm) hcov hdisj hR hB
  refine ⟨P, Q, hd, hu, hp, le_trans hqp hp, ?_⟩
  rcases hside with hRB | hBR
  · exact Or.inl ⟨fun u hu v hv hne => (hRB.2.2.1 u hu v hv hne).2,
                  fun u hu v hv hne => (hRB.2.2.2.1 u hu v hv hne).2⟩
  · exact Or.inr ⟨fun u hu v hv hne => (hBR.2.2.1 u hu v hv hne).2,
                  fun u hu v hv hne => (hBR.2.2.2.1 u hu v hv hne).2⟩

end Core


end CoprimeStability
