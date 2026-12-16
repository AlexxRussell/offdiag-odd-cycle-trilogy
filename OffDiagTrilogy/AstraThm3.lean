module

public import Mathlib

@[expose] public section

/-!
# Stock Lean 4.33.1 Formalization of Theorem 3 (`R_3(C_9) = 33` — $K_{5,5}$ Dichotomy & Stability)

Formalizes Section 2 of the nine-cycle argument:
1. `c10_no_sep2_chord`: unconditionally, a `C_10` in a `C_9`-free graph has no sep-2 chords.
2. `c10_ext_deg_le_five`: any external vertex `x ∉ C_10` has `≤ 5` neighbors on `C_10`, with
   equality ONLY when `N(x) ∩ C_10` is `Even` or `Odd`!
3. `c10_no_sep4_chord_of_ext5`: if an external vertex hits all 5 `Even` or all 5 `Odd`
   vertices of `C_10`, then NO sep-4 (hence no same-parity) chords exist on `C_10`!
4. `astra_k55_dichotomy`: for a max-edge `C_10` in a `C_9`-free graph, EITHER every external
   vertex has `≤ 4` neighbors on `C_10` (**Branch B**), OR `C_10` induces a complete bipartite
   **$K_{5,5}$** (**Branch A**)!
5. `astra_k55_stability` & `astra_k55_outside_vertex_33`: in **Branch A** (`K_{5,5}` on `(A, B)`),
   both extended sets `A', B'` are red-independent and disjoint; under `R(C_9, C_9) ≤ 17` on
   `Fin 33`, `A'.card ≤ 16`, `B'.card ≤ 16`, and `∃ w ∉ A' ∪ B'` with `≤ 1` red neighbor in `A ∪ B`!

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).
-/

namespace R3C9Thm3

open SimpleGraph

/-- Helper: build `cycleGraph 9 ⊑ G` from 9 pairwise distinct vertices `f : Fin 9 → V`
    with consecutive adjacencies `G.Adj (f i) (f (i + 1))`. -/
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
    subst hb
    exact (hadj b).symm
  · have ha : b = a + 1 := by
      have : b - a + a = 1 + a := congrArg (· + a) h2
      simpa [sub_add_cancel, add_comm] using this
    subst ha
    exact hadj a

/-- Adjacency of consecutive vertices in `cycleGraph 10`. -/
lemma cycleGraph10_step (i : Fin 10) : (cycleGraph 10).Adj i (i + 1) := by
  rw [cycleGraph_adj]
  right
  have h : ∀ j : Fin 10, (j + 1) - j = 1 := by decide
  exact h i

/-- Fast injectivity helper for `k ↦ if k = 0 then x else φ (i + off k)` with `x ∉ range φ`. -/
lemma inj_ext_fin10 {V : Type} {G : SimpleGraph V} (φ : (cycleGraph 10).Copy G)
    {x : V} (hx : ∀ j : Fin 10, φ j ≠ x) (i : Fin 10) (off : Fin 9 → Fin 10)
    (hoff : ∀ a b : Fin 9, a ≠ 0 → b ≠ 0 → off a = off b → a = b) :
    Function.Injective (fun k : Fin 9 => if k = 0 then x else φ (i + off k)) := by
  intro a b hab
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · exact ha.trans hb.symm
  · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab.symm (hx _)
  · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab (hx _)
  · simp only [ha, hb, ↓reduceIte] at hab
    exact hoff a b ha hb (add_left_cancel (φ.injective hab))

def evenFin10 : Finset (Fin 10) := Finset.univ.filter (fun i : Fin 10 => i.val % 2 = 0)
def oddFin10 : Finset (Fin 10) := Finset.univ.filter (fun i : Fin 10 => i.val % 2 = 1)

/-- Pure finite check on `Fin 10`: any subset avoiding step-3 pairs has card `≤ 5`,
    with equality ONLY for `evenFin10` or `oddFin10`. -/
lemma fin10_no_sep3_bound (S : Finset (Fin 10))
    (hno3 : ∀ i : Fin 10, i ∈ S → (i + 3) ∉ S) :
    S.card ≤ 5 ∧ (S.card = 5 → S = evenFin10 ∨ S = oddFin10) := by
  let b : Fin 10 → ℕ := fun i => if i ∈ S then 1 else 0
  have hpair : ∀ a c : Fin 10, c = a + 3 → b a + b c ≤ 1 := by
    intro a c hc; subst hc; dsimp [b]
    by_cases ha : a ∈ S
    · simp [ha, hno3 a ha]
    · simp [ha]; split_ifs <;> omega
  have hsum : S.card = (b 0 + b 3) + (b 6 + b 9) + (b 2 + b 5) + (b 8 + b 1) + (b 4 + b 7) := by
    have hU : (Finset.univ : Finset (Fin 10)) =
        {0, 3, 6, 9, 2, 5, 8, 1, 4, 7} := by decide
    have hcard : S.card = ∑ i : Fin 10, b i := by simp [b]
    rw [hcard, hU]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    omega
  have p0 := hpair 0 3 (by decide)
  have p1 := hpair 6 9 (by decide)
  have p2 := hpair 2 5 (by decide)
  have p3 := hpair 8 1 (by decide)
  have p4 := hpair 4 7 (by decide)
  constructor
  · omega
  · intro h5
    have htight : b 0 + b 3 = 1 ∧ b 6 + b 9 = 1 ∧ b 2 + b 5 = 1 ∧ b 8 + b 1 = 1 ∧ b 4 + b 7 = 1 := by
      omega
    have hno3' : ∀ a c : Fin 10, c = a + 3 → a ∈ S → c ∉ S := fun a c hc ha => hc ▸ hno3 a ha
    have hmem_of : ∀ a c : Fin 10, b a + b c = 1 → a ∉ S → c ∈ S := by
      intro a c h1 ha; dsimp [b] at h1; simp [ha] at h1; by_contra hc; simp [hc] at h1
    have hmem_of' : ∀ a c : Fin 10, b a + b c = 1 → c ∉ S → a ∈ S := by
      intro a c h1 hc; dsimp [b] at h1; simp [hc] at h1; by_contra ha; simp [ha] at h1
    by_cases h0 : (0 : Fin 10) ∈ S
    · left
      have h3 : (3 : Fin 10) ∉ S := hno3' 0 3 (by decide) h0
      have h7 : (7 : Fin 10) ∉ S := fun h => hno3' 7 0 (by decide) h h0
      have h4 : (4 : Fin 10) ∈ S := hmem_of' 4 7 htight.2.2.2.2 h7
      have h1 : (1 : Fin 10) ∉ S := fun h => hno3' 1 4 (by decide) h h4
      have h8 : (8 : Fin 10) ∈ S := hmem_of' 8 1 htight.2.2.2.1 h1
      have h5' : (5 : Fin 10) ∉ S := fun h => hno3' 5 8 (by decide) h h8
      have h2 : (2 : Fin 10) ∈ S := hmem_of' 2 5 htight.2.2.1 h5'
      have h9 : (9 : Fin 10) ∉ S := fun h => hno3' 9 2 (by decide) h h2
      have h6 : (6 : Fin 10) ∈ S := hmem_of' 6 9 htight.2.1 h9
      ext i; fin_cases i <;> simp [evenFin10, h0, h1, h2, h3, h4, h5', h6, h7, h8, h9]
    · right
      have h3 : (3 : Fin 10) ∈ S := hmem_of 0 3 htight.1 h0
      have h6 : (6 : Fin 10) ∉ S := hno3' 3 6 (by decide) h3
      have h9 : (9 : Fin 10) ∈ S := hmem_of 6 9 htight.2.1 h6
      have h2 : (2 : Fin 10) ∉ S := hno3' 9 2 (by decide) h9
      have h5' : (5 : Fin 10) ∈ S := hmem_of 2 5 htight.2.2.1 h2
      have h8 : (8 : Fin 10) ∉ S := hno3' 5 8 (by decide) h5'
      have h1 : (1 : Fin 10) ∈ S := hmem_of 8 1 htight.2.2.2.1 h8
      have h4 : (4 : Fin 10) ∉ S := hno3' 1 4 (by decide) h1
      have h7 : (7 : Fin 10) ∈ S := hmem_of 4 7 htight.2.2.2.2 h4
      ext i; fin_cases i <;> simp [oddFin10, h0, h1, h2, h3, h4, h5', h6, h7, h8, h9]

/-- **Lemma 3.1 (No Sep-2 Chords on `C_10` in a `C_9`-Free Graph):** -/
theorem c10_no_sep2_chord {V : Type} {G : SimpleGraph V}
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (φ : (cycleGraph 10).Copy G) (i : Fin 10) :
    ¬ G.Adj (φ i) (φ (i + 2)) := by
  intro hch
  apply hno9
  let off : Fin 9 → Fin 10 := ![0, 2, 3, 4, 5, 6, 7, 8, 9]
  apply mkCopyCycle9 (fun k => φ (i + off k))
  · intro a b hab
    have h1 : off a = off b := add_left_cancel (φ.injective hab)
    exact (by decide : ∀ a b : Fin 9, off a = off b → a = b) a b h1
  · intro k
    have hstep : ∀ a : Fin 10, G.Adj (φ a) (φ (a + 1)) := fun a => φ.toHom.map_rel (cycleGraph10_step a)
    fin_cases k <;> dsimp [off]
    · simpa using hch
    all_goals
      have hadd : ∀ (c d : Fin 10), d = c + 1 → G.Adj (φ (i + c)) (φ (i + d)) := by
        intro c d hd; subst hd; simpa [add_assoc] using hstep (i + c)
      exact hadd _ _ (by decide)

/-- **Lemma 3.2 (External Vertex Degree on `C_10` is `≤ 5`, Equality Only on Even/Odd):** -/
theorem c10_ext_no_sep3 {V : Type} {G : SimpleGraph V}
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (φ : (cycleGraph 10).Copy G)
    {x : V} (hx : ∀ j : Fin 10, φ j ≠ x) (i : Fin 10) :
    ¬ (G.Adj x (φ i) ∧ G.Adj x (φ (i + 3))) := by
  rintro ⟨hxi, hxi3⟩
  apply hno9
  let off : Fin 9 → Fin 10 := ![0, 3, 4, 5, 6, 7, 8, 9, 0]
  apply mkCopyCycle9 (fun k => if k = 0 then x else φ (i + off k))
  · exact inj_ext_fin10 φ hx i off (by decide)
  · intro k
    have hadd : ∀ (c d : Fin 10), d = c + 1 → G.Adj (φ (i + c)) (φ (i + d)) := by
      intro c d hd; subst hd; simpa [add_assoc] using φ.toHom.map_rel (cycleGraph10_step (i + c))
    fin_cases k <;> dsimp [off]
    · exact hxi3
    · exact hadd 3 4 (by decide)
    · exact hadd 4 5 (by decide)
    · exact hadd 5 6 (by decide)
    · exact hadd 6 7 (by decide)
    · exact hadd 7 8 (by decide)
    · exact hadd 8 9 (by decide)
    · exact hadd 9 0 (by decide)
    · simpa using hxi.symm

theorem c10_ext_deg_le_five {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (φ : (cycleGraph 10).Copy G)
    {x : V} (hx : ∀ j : Fin 10, φ j ≠ x) :
    let S := Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i))
    S.card ≤ 5 ∧ (S.card = 5 → S = evenFin10 ∨ S = oddFin10) := by
  intro S
  apply fin10_no_sep3_bound S
  intro i hi hi3
  exact c10_ext_no_sep3 hno9 φ hx i ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hi3).2⟩

/-- **Lemma 3.3 (No Sep-4 Chords if Any External Vertex Hits All Even or All Odd Vertices):** -/
theorem c10_no_sep4_chord_of_ext5 {V : Type} {G : SimpleGraph V}
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (φ : (cycleGraph 10).Copy G)
    {x : V} (hx : ∀ j : Fin 10, φ j ≠ x)
    (heo : (∀ j : Fin 10, j.val % 2 = 0 → G.Adj x (φ j)) ∨
           (∀ j : Fin 10, j.val % 2 = 1 → G.Adj x (φ j)))
    (i : Fin 10) :
    ¬ G.Adj (φ i) (φ (i + 4)) := by
  intro hch
  apply hno9
  have hpar : (G.Adj x (φ (i + 2)) ∧ G.Adj x (φ (i + 8))) ∨
              (G.Adj x (φ (i + 1)) ∧ G.Adj x (φ (i + 9))) := by
    have hmod : ∀ a : Fin 10,
        ((a + 2 : Fin 10).val % 2 = a.val % 2 ∧ (a + 8 : Fin 10).val % 2 = a.val % 2) ∧
        ((a + 1 : Fin 10).val % 2 ≠ a.val % 2 ∧ (a + 9 : Fin 10).val % 2 ≠ a.val % 2) := by decide
    rcases hmod i with ⟨⟨h2, h8⟩, ⟨h1, h9⟩⟩
    rcases heo with hev | hodd
    · by_cases hi0 : i.val % 2 = 0
      · exact Or.inl ⟨hev _ (h2.trans hi0), hev _ (h8.trans hi0)⟩
      · exact Or.inr ⟨hev _ (by omega), hev _ (by omega)⟩
    · by_cases hi1 : i.val % 2 = 1
      · exact Or.inl ⟨hodd _ (h2.trans hi1), hodd _ (h8.trans hi1)⟩
      · exact Or.inr ⟨hodd _ (by omega), hodd _ (by omega)⟩
  have hfwd : ∀ (c d : Fin 10), d = c + 1 → G.Adj (φ (i + c)) (φ (i + d)) := by
    intro c d hd; subst hd; simpa [add_assoc] using φ.toHom.map_rel (cycleGraph10_step (i + c))
  have hbwd : ∀ (c d : Fin 10), c = d + 1 → G.Adj (φ (i + c)) (φ (i + d)) := by
    intro c d hc; exact (hfwd d c hc).symm
  rcases hpar with ⟨hx2, hx8⟩ | ⟨hx1, hx9⟩
  · let off : Fin 9 → Fin 10 := ![0, 2, 1, 0, 4, 5, 6, 7, 8]
    apply mkCopyCycle9 (fun k => if k = 0 then x else φ (i + off k))
    · exact inj_ext_fin10 φ hx i off (by decide)
    · intro k; fin_cases k <;> dsimp [off]
      · exact hx2
      · exact hbwd 2 1 (by decide)
      · exact hbwd 1 0 (by decide)
      · simpa using hch
      · exact hfwd 4 5 (by decide)
      · exact hfwd 5 6 (by decide)
      · exact hfwd 6 7 (by decide)
      · exact hfwd 7 8 (by decide)
      · exact hx8.symm
  · let off : Fin 9 → Fin 10 := ![0, 1, 0, 4, 5, 6, 7, 8, 9]
    apply mkCopyCycle9 (fun k => if k = 0 then x else φ (i + off k))
    · exact inj_ext_fin10 φ hx i off (by decide)
    · intro k; fin_cases k <;> dsimp [off]
      · exact hx1
      · exact hbwd 1 0 (by decide)
      · simpa using hch
      · exact hfwd 4 5 (by decide)
      · exact hfwd 5 6 (by decide)
      · exact hfwd 6 7 (by decide)
      · exact hfwd 7 8 (by decide)
      · exact hfwd 8 9 (by decide)
      · exact hx9.symm

/-- Number of ordered internal edges of a `C_10` copy `φ` (equals `2 * e(G[C_10])`). -/
def c10EdgeScore {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : (cycleGraph 10).Copy G) : ℕ :=
  (Finset.univ.filter (fun p : Fin 10 × Fin 10 => G.Adj (φ p.1) (φ p.2))).card

/-- **Theorem 3A (Max-Density `C_10` $K_{5,5}$ Dichotomy):** -/
theorem astra_k55_dichotomy {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (φ : (cycleGraph 10).Copy G)
    (hmax : ∀ ψ : (cycleGraph 10).Copy G, c10EdgeScore ψ ≤ c10EdgeScore φ) :
    (∀ x : V, (∀ j : Fin 10, φ j ≠ x) →
      (Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i))).card ≤ 4) ∨
    (∀ a b : Fin 10, a.val % 2 = 0 → b.val % 2 = 1 → G.Adj (φ a) (φ b)) := by
  by_cases hB : ∀ x : V, (∀ j : Fin 10, φ j ≠ x) →
      (Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i))).card ≤ 4
  · exact Or.inl hB
  · right
    push Not at hB
    obtain ⟨x, hx, hgt4⟩ := hB
    obtain ⟨hle5, heq5⟩ := c10_ext_deg_le_five hno9 φ hx
    have hcard5 : (Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i))).card = 5 := by omega
    have heo_set := heq5 hcard5
    have heo : (∀ j : Fin 10, j.val % 2 = 0 → G.Adj x (φ j)) ∨
               (∀ j : Fin 10, j.val % 2 = 1 → G.Adj x (φ j)) := by
      rcases heo_set with hE | hO
      · left; intro j hj
        have : j ∈ Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i)) := by
          rw [hE]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact (Finset.mem_filter.mp this).2
      · right; intro j hj
        have : j ∈ Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i)) := by
          rw [hO]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact (Finset.mem_filter.mp this).2
    have hdiff_all : ∀ u v : Fin 10, u.val % 2 = v.val % 2 →
        u = v ∨ v = u + 2 ∨ u = v + 2 ∨ v = u + 4 ∨ u = v + 4 := by decide
    have hno_same : ∀ u v : Fin 10, u.val % 2 = v.val % 2 → ¬ G.Adj (φ u) (φ v) := by
      intro u v hpar hadj
      rcases hdiff_all u v hpar with rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact c10_no_sep2_chord hno9 φ u hadj
      · exact c10_no_sep2_chord hno9 φ v hadj.symm
      · exact c10_no_sep4_chord_of_ext5 hno9 φ hx heo u hadj
      · exact c10_no_sep4_chord_of_ext5 hno9 φ hx heo v hadj.symm
    have hpar_c10 : ∀ a b : Fin 10, (cycleGraph 10).Adj a b → a.val % 2 ≠ b.val % 2 := by
      intro a b hab; rw [cycleGraph_adj] at hab; revert a b hab; decide
    have hdeg_full : ∀ w : Fin 10,
        (∀ j : Fin 10, j.val % 2 ≠ w.val % 2 → G.Adj x (φ j)) →
        (∀ j : Fin 10, j.val % 2 = w.val % 2 → ¬ G.Adj x (φ j)) →
        ∀ j : Fin 10, j.val % 2 ≠ w.val % 2 → G.Adj (φ w) (φ j) := by
      intro w hxhit hxmiss
      let g : Fin 10 → V := fun i => if i = w then x else φ i
      have hginj : Function.Injective g := by
        intro u v huv; dsimp [g] at huv
        split_ifs at huv with hu hv hv
        · exact hu.trans hv.symm
        · exact absurd huv.symm (hx v)
        · exact absurd huv (hx u)
        · exact φ.injective huv
      have hgnbr : ∀ {a b : Fin 10}, (cycleGraph 10).Adj a b → G.Adj (g a) (g b) := by
        intro a b hab
        have hpar_ab := hpar_c10 a b hab
        dsimp [g]
        split_ifs with ha hb hb
        · subst ha hb; exact absurd hab ((cycleGraph 10).loopless.irrefl _)
        · subst ha; exact hxhit b (Ne.symm hpar_ab)
        · subst hb; exact (hxhit a hpar_ab).symm
        · exact φ.toHom.map_rel hab
      let ψ : (cycleGraph 10).Copy G := ⟨⟨g, hgnbr⟩, hginj⟩
      have hle := hmax ψ
      have hscore_diff : ∀ (f1 : Fin 10 → V),
          (∀ j : Fin 10, j.val % 2 = w.val % 2 → ¬ G.Adj (f1 w) (f1 j)) →
          (Finset.univ.filter (fun p : Fin 10 × Fin 10 => G.Adj (f1 p.1) (f1 p.2))).card =
          (Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ w ∧ p.2 ≠ w ∧ G.Adj (f1 p.1) (f1 p.2))).card +
          2 * (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (f1 w) (f1 j))).card := by
        intro f1 hsame1
        let A := Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ w ∧ p.2 ≠ w ∧ G.Adj (f1 p.1) (f1 p.2))
        let B1 := Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 = w ∧ p.2 ≠ w ∧ G.Adj (f1 p.1) (f1 p.2))
        let B2 := Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ w ∧ p.2 = w ∧ G.Adj (f1 p.1) (f1 p.2))
        have hpart : Finset.univ.filter (fun p : Fin 10 × Fin 10 => G.Adj (f1 p.1) (f1 p.2)) = A ∪ (B1 ∪ B2) := by
          ext ⟨u, v⟩
          simp only [A, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro huv
            by_cases hu : u = w
            · right; left; refine ⟨hu, ?_, huv⟩
              intro hv; subst hu hv; exact G.loopless.irrefl _ huv
            · by_cases hv : v = w
              · right; right; exact ⟨hu, hv, huv⟩
              · left; exact ⟨hu, hv, huv⟩
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
        have hd1 : Disjoint A (B1 ∪ B2) := by
          rw [Finset.disjoint_left]; intro ⟨u, v⟩ hA hB
          simp only [A, B1, B2, Finset.mem_union, Finset.mem_filter] at hA hB
          rcases hB with ⟨_, rfl, _, _⟩ | ⟨_, _, rfl, _⟩
          · exact hA.2.1 rfl
          · exact hA.2.2.1 rfl
        have hd2 : Disjoint B1 B2 := by
          rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
          simp only [B1, B2, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
        rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
        let J := Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (f1 w) (f1 j))
        have hB1 : B1.card = J.card := by
          apply Finset.card_bij (fun p _ => p.2)
          · intro ⟨u, v⟩ hp
            simp only [B1, J, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases hp with ⟨rfl, _, huv⟩
            exact ⟨fun hpeq => hsame1 v hpeq huv, huv⟩
          · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hv
            simp only [B1, Finset.mem_filter] at h1 h2
            exact Prod.ext (h1.2.1.trans h2.2.1.symm) hv
          · intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨(w, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun h => hj.1 (by dsimp at h; rw [h]), hj.2⟩, rfl⟩
        have hB2 : B2.card = J.card := by
          apply Finset.card_bij (fun p _ => p.1)
          · intro ⟨u, v⟩ hp
            simp only [B2, J, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases hp with ⟨_, rfl, huv⟩
            exact ⟨fun hpeq => hsame1 u hpeq huv.symm, huv.symm⟩
          · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hu
            simp only [B2, Finset.mem_filter] at h1 h2
            exact Prod.ext hu (h1.2.2.1.trans h2.2.2.1.symm)
          · intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨(j, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hj.1 (by dsimp at h; rw [h]), rfl, hj.2.symm⟩, rfl⟩
        rw [hB1, hB2]; dsimp only [A, J]; omega
      have hψ_val : ∀ i : Fin 10, ψ i = g i := fun _ => rfl
      have hψ_same : ∀ j : Fin 10, j.val % 2 = w.val % 2 → ¬ G.Adj (ψ w) (ψ j) := by
        intro j hpar
        rw [hψ_val, hψ_val]; dsimp [g]; rw [if_pos rfl]
        by_cases hj : j = w
        · rw [if_pos hj]; exact G.loopless.irrefl _
        · rw [if_neg hj]; exact hxmiss j hpar
      have hφ_same : ∀ j : Fin 10, j.val % 2 = w.val % 2 → ¬ G.Adj (φ w) (φ j) :=
        fun j hpar => hno_same w j hpar.symm
      have hA_eq :
          (Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ w ∧ p.2 ≠ w ∧ G.Adj (ψ p.1) (ψ p.2))) =
          (Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ w ∧ p.2 ≠ w ∧ G.Adj (φ p.1) (φ p.2))) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hψ_val, g]
        constructor <;> rintro ⟨hu, hv, huv⟩
        · rw [if_neg hu, if_neg hv] at huv; exact ⟨hu, hv, huv⟩
        · rw [if_neg hu, if_neg hv]; exact ⟨hu, hv, huv⟩
      have hψ_sc := hscore_diff (fun i => ψ i) hψ_same
      have hφ_sc := hscore_diff (fun i => φ i) hφ_same
      have hψ_opp : (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (ψ w) (ψ j))).card =
          (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2)).card := by
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hψ_val, g, ↓reduceIte]
        constructor
        · exact fun h => h.1
        · intro hpar
          have hjw : j ≠ w := fun h => hpar (by subst h; rfl)
          rw [if_neg hjw]
          exact ⟨hpar, hxhit j hpar⟩
      have hφ_sub : (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (φ w) (φ j))) ⊆
          Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2) := by
        intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      have hge_opp : (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2)).card ≤
          (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (φ w) (φ j))).card := by
        unfold c10EdgeScore at hle
        rw [hψ_sc, hφ_sc, hA_eq, hψ_opp] at hle
        omega
      have heq_set : (Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (φ w) (φ j))) =
          Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2) :=
        Finset.eq_of_subset_of_card_le hφ_sub hge_opp
      intro j hpar
      have hj_in : j ∈ Finset.univ.filter (fun j : Fin 10 => j.val % 2 ≠ w.val % 2 ∧ G.Adj (φ w) (φ j)) := by
        rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩
      exact (Finset.mem_filter.mp hj_in).2.2
    rcases heo_set with hE | hO
    · intro a b ha hb
      have hmiss : ∀ j : Fin 10, j.val % 2 = b.val % 2 → ¬ G.Adj x (φ j) := by
        intro j hj hxj
        have : j ∈ Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
        rw [hE] at this; have h0 := (Finset.mem_filter.mp this).2; omega
      have hhit : ∀ j : Fin 10, j.val % 2 ≠ b.val % 2 → G.Adj x (φ j) := by
        intro j hj
        have : j ∈ evenFin10 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← hE] at this; exact (Finset.mem_filter.mp this).2
      exact (hdeg_full b hhit hmiss a (by omega)).symm
    · intro a b ha hb
      have hmiss : ∀ j : Fin 10, j.val % 2 = a.val % 2 → ¬ G.Adj x (φ j) := by
        intro j hj hxj
        have : j ∈ Finset.univ.filter (fun i : Fin 10 => G.Adj x (φ i)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
        rw [hO] at this; have h1 := (Finset.mem_filter.mp this).2; omega
      have hhit : ∀ j : Fin 10, j.val % 2 ≠ a.val % 2 → G.Adj x (φ j) := by
        intro j hj
        have : j ∈ oddFin10 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← hO] at this; exact (Finset.mem_filter.mp this).2
      exact hdeg_full a hhit hmiss b (by omega)

/-! ### Theorem 3B: Branch A ($K_{5,5}$) Stability & `|A'|, |B'| ≤ 16` -/

private lemma exists_five_elems {V : Type} [DecidableEq V] {S : Finset V} (hS : S.card = 5) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ ∀ i : Fin 5, f i ∈ S := by
  have heq : Fintype.card {x // x ∈ S} = 5 := by simpa using hS
  let e : Fin 5 ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq heq).symm
  exact ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h), fun i => (e i).property⟩

private lemma exists_five_with_one {V : Type} [DecidableEq V] {S : Finset V} (hS : S.card = 5)
    {a₀ : V} (ha₀ : a₀ ∈ S) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i : Fin 5, f i ∈ S) ∧ f 0 = a₀ := by
  have hcard4 : (S.erase a₀).card = 4 := by rw [Finset.card_erase_of_mem ha₀, hS]
  have heq : Fintype.card {x // x ∈ S.erase a₀} = 4 := by simpa using hcard4
  let e : Fin 4 ≃ {x // x ∈ S.erase a₀} := (Fintype.equivFinOfCardEq heq).symm
  let f : Fin 5 → V := fun i =>
    if h : i.val = 0 then a₀ else (e ⟨i.val - 1, by omega⟩).val
  refine ⟨f, ?_, ?_, by simp [f]⟩
  · intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (Finset.mem_erase.mp (e ⟨j.val - 1, by omega⟩).2).1
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      exact absurd hij (Finset.mem_erase.mp (e ⟨i.val - 1, by omega⟩).2).1
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      have hidx := congrArg Fin.val (e.injective (Subtype.ext hij))
      dsimp at hidx; exact Fin.ext (by omega)
  · intro i; dsimp [f]
    split_ifs
    · exact ha₀
    · exact Finset.mem_of_mem_erase (e _).2

private lemma exists_five_with_two {V : Type} [DecidableEq V] {S : Finset V} (hS : S.card = 5)
    {a₀ a₁ : V} (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S) (hne : a₀ ≠ a₁) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i : Fin 5, f i ∈ S) ∧ f 0 = a₀ ∧ f 1 = a₁ := by
  have h1mem : a₁ ∈ S.erase a₀ := Finset.mem_erase.mpr ⟨hne.symm, ha₁⟩
  let S' := (S.erase a₀).erase a₁
  have hcard3 : S'.card = 3 := by
    rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem ha₀, hS]
  have heq : Fintype.card {x // x ∈ S'} = 3 := by simpa using hcard3
  let e : Fin 3 ≃ {x // x ∈ S'} := (Fintype.equivFinOfCardEq heq).symm
  let f : Fin 5 → V := fun i =>
    if h0 : i.val = 0 then a₀
    else if h1 : i.val = 1 then a₁
    else (e ⟨i.val - 2, by omega⟩).val
  have hne0 : ∀ k : Fin 3, (e k).val ≠ a₀ := fun k =>
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (e k).2)).1
  have hne1 : ∀ k : Fin 3, (e k).val ≠ a₁ := fun k => (Finset.mem_erase.mp (e k).2).1
  refine ⟨f, ?_, ?_, by simp [f], by simp [f]⟩
  · intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · by_cases hj1 : j.val = 1
      · simp only [f, hi0, hj1, ↓reduceDIte] at hij; exact absurd hij hne
      · simp only [f, hi0, hj0, hj1, ↓reduceDIte] at hij; exact absurd hij.symm (hne0 _)
    · by_cases hi1 : i.val = 1
      · simp only [f, hj0, hi1, ↓reduceDIte] at hij; exact absurd hij.symm hne
      · simp only [f, hi0, hj0, hi1, ↓reduceDIte] at hij; exact absurd hij (hne0 _)
    · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · exact Fin.ext (hi1.trans hj1.symm)
      · simp only [f, hj0, hi1, hj1, ↓reduceDIte] at hij; exact absurd hij.symm (hne1 _)
      · simp only [f, hi0, hi1, hj1, ↓reduceDIte] at hij; exact absurd hij (hne1 _)
      · simp only [f, hi0, hj0, hi1, hj1, ↓reduceDIte] at hij
        have hidx := congrArg Fin.val (e.injective (Subtype.ext hij))
        dsimp at hidx; exact Fin.ext (by omega)
  · intro i; dsimp [f]
    split_ifs
    · exact ha₀
    · exact ha₁
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (e _).2)

/-- Zero-branching injectivity helper for tagged vertices drawn from `{u, v} ⊔ X ⊔ Y`. -/
private lemma inj_tagged_cycle9 {V : Type} {X Y : Finset V} (hdisj : Disjoint X Y)
    {xf yf : Fin 5 → V} (hxinj : Function.Injective xf) (hyinj : Function.Injective yf)
    (hxmem : ∀ i, xf i ∈ X) (hymem : ∀ i, yf i ∈ Y)
    {u v : V} (huX : u ∉ X) (huY : u ∉ Y) (hvX : v ∉ X) (hvY : v ∉ Y) (huv : u ≠ v)
    (tag : Fin 9 → Fin 4) (idx : Fin 9 → Fin 5)
    (htag_idx : ∀ a b : Fin 9, tag a = tag b → (tag a = 0 ∨ tag a = 1 → a = b) ∧ (idx a = idx b → a = b)) :
    Function.Injective (fun k : Fin 9 =>
      match tag k with
      | 0 => u
      | 1 => v
      | 2 => xf (idx k)
      | 3 => yf (idx k)) := by
  have hXY : ∀ a b, xf a ≠ yf b := fun a b h =>
    Finset.disjoint_left.mp hdisj (hxmem a) (h ▸ hymem b)
  intro a b hab
  by_cases hteq : tag a = tag b
  · have hpair := htag_idx a b hteq
    cases ha : tag a using Fin.cases with
    | zero => exact hpair.1 (Or.inl ha)
    | succ t1 =>
      cases t1 using Fin.cases with
      | zero => exact hpair.1 (Or.inr ha)
      | succ t2 =>
        cases t2 using Fin.cases with
        | zero =>
          have hb : tag b = 2 := hteq.symm.trans ha
          simp only [ha, hb] at hab
          exact hpair.2 (hxinj hab)
        | succ t3 =>
          have h3 : t3 = 0 := Fin.eq_zero t3
          subst h3
          have hb : tag b = 3 := hteq.symm.trans ha
          simp only [ha, hb] at hab
          exact hpair.2 (hyinj hab)
  · exfalso
    have hu_xf : ∀ i, u ≠ xf i := fun i h => huX (h ▸ hxmem i)
    have hu_yf : ∀ i, u ≠ yf i := fun i h => huY (h ▸ hymem i)
    have hv_xf : ∀ i, v ≠ xf i := fun i h => hvX (h ▸ hxmem i)
    have hv_yf : ∀ i, v ≠ yf i := fun i h => hvY (h ▸ hymem i)
    generalize hta : tag a = ta at hteq
    generalize htb : tag b = tb at hteq
    dsimp only at hab
    rw [hta, htb] at hab
    fin_cases ta <;> fin_cases tb <;> dsimp only at hab hteq
    all_goals first
      | exact absurd rfl hteq
      | exact huv hab | exact huv hab.symm
      | exact hu_xf _ hab | exact hu_xf _ hab.symm
      | exact hu_yf _ hab | exact hu_yf _ hab.symm
      | exact hv_xf _ hab | exact hv_xf _ hab.symm
      | exact hv_yf _ hab | exact hv_yf _ hab.symm
      | exact hXY _ _ hab | exact hXY _ _ hab.symm

/-- **Theorem 3B (Complete $K_{5,5}$ Stability in a $C_9$-Free Graph):** -/
theorem astra_k55_stability {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {A B : Finset V} (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hdisj : Disjoint A B)
    (hK55 : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    let A' := A ∪ Finset.univ.filter (fun v : V => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter (G.Adj v)).card)
    let B' := B ∪ Finset.univ.filter (fun v : V => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter (G.Adj v)).card)
    Disjoint A' B' ∧
    (∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v) ∧
    (∀ u ∈ B', ∀ v ∈ B', ¬ G.Adj u v) := by
  intro A' B'
  have hside : ∀ (X Y : Finset V), X.card = 5 → Y.card = 5 → Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧
      (∀ v : V, v ∉ X → v ∉ Y → ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.Adj v x ∧ G.Adj v y)) ∧
      (∀ u v : V, u ∉ X → u ∉ Y → v ∉ X → v ∉ Y →
        2 ≤ (Y.filter (G.Adj u)).card → 2 ≤ (Y.filter (G.Adj v)).card → ¬ G.Adj u v) := by
    intro X Y hX5 hY5 hdXY hXY
    refine ⟨?_, ?_, ?_⟩
    · -- (i) X is independent: 9-cycle xf 0 - xf 1 - yf 0 - xf 2 - yf 1 - xf 3 - yf 2 - xf 4 - yf 3
      intro x₀ hx₀ x₁ hx₁ h01
      have hne01 : x₀ ≠ x₁ := fun h => G.loopless.irrefl _ (h ▸ h01)
      obtain ⟨xf, hxinj, hxmem, hx0, hx1⟩ := exists_five_with_two hX5 hx₀ hx₁ hne01
      obtain ⟨yf, hyinj, hymem⟩ := exists_five_elems hY5
      apply hno9
      let tag : Fin 9 → Fin 4 := ![2, 2, 3, 2, 3, 2, 3, 2, 3]
      let idx : Fin 9 → Fin 5 := ![0, 1, 0, 2, 1, 3, 2, 4, 3]
      let f : Fin 9 → V := fun k => if tag k = 2 then xf (idx k) else yf (idx k)
      apply mkCopyCycle9 f
      · intro a b hab
        have hXY_ne : ∀ i j, xf i ≠ yf j := fun i j h =>
          Finset.disjoint_left.mp hdXY (hxmem i) (h ▸ hymem j)
        by_cases ha : tag a = 2 <;> by_cases hb : tag b = 2
        · simp only [f, ha, hb, ↓reduceIte] at hab
          exact (by decide : ∀ a b : Fin 9, tag a = 2 → tag b = 2 → idx a = idx b → a = b) a b ha hb (hxinj hab)
        · simp only [f, ha, hb, ↓reduceIte] at hab; exact absurd hab (hXY_ne _ _)
        · simp only [f, ha, hb, ↓reduceIte] at hab; exact absurd hab.symm (hXY_ne _ _)
        · simp only [f, ha, hb, ↓reduceIte] at hab
          exact (by decide : ∀ a b : Fin 9, tag a ≠ 2 → tag b ≠ 2 → idx a = idx b → a = b) a b ha hb (hyinj hab)
      · intro k; fin_cases k <;> dsimp [f, tag, idx]
        · rw [hx0, hx1]; exact h01
        · exact hXY _ (hxmem 1) _ (hymem 0)
        · exact (hXY _ (hxmem 2) _ (hymem 0)).symm
        · exact hXY _ (hxmem 2) _ (hymem 1)
        · exact (hXY _ (hxmem 3) _ (hymem 1)).symm
        · exact hXY _ (hxmem 3) _ (hymem 2)
        · exact (hXY _ (hxmem 4) _ (hymem 2)).symm
        · exact hXY _ (hxmem 4) _ (hymem 3)
        · exact (hXY _ (hxmem 0) _ (hymem 3)).symm
    · -- (ii) No external v touches both X and Y: v - xf 0 - yf 1 - xf 1 - yf 2 - xf 2 - yf 3 - xf 3 - yf 0
      intro v hvX hvY x₀ hx₀ y₀ hy₀ ⟨hvx₀, hvy₀⟩
      obtain ⟨xf, hxinj, hxmem, hx0⟩ := exists_five_with_one hX5 hx₀
      obtain ⟨yf, hyinj, hymem, hy0⟩ := exists_five_with_one hY5 hy₀
      apply hno9
      let tag : Fin 9 → Fin 4 := ![0, 2, 3, 2, 3, 2, 3, 2, 3]
      let idx : Fin 9 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 3, 0]
      let f : Fin 9 → V := fun k =>
        if tag k = 0 then v else if tag k = 2 then xf (idx k) else yf (idx k)
      apply mkCopyCycle9 f
      · intro a b hab
        have hXY_ne : ∀ i j, xf i ≠ yf j := fun i j h =>
          Finset.disjoint_left.mp hdXY (hxmem i) (h ▸ hymem j)
        by_cases ha0 : tag a = 0 <;> by_cases hb0 : tag b = 0
        · exact (by decide : ∀ a b : Fin 9, tag a = 0 → tag b = 0 → a = b) a b ha0 hb0
        · simp only [f, ha0, hb0, ↓reduceIte] at hab
          split_ifs at hab
          · exact absurd (hab ▸ hxmem _) hvX
          · exact absurd (hab ▸ hymem _) hvY
        · simp only [f, ha0, hb0, ↓reduceIte] at hab
          split_ifs at hab
          · exact absurd (hab.symm ▸ hxmem _) hvX
          · exact absurd (hab.symm ▸ hymem _) hvY
        · by_cases ha2 : tag a = 2 <;> by_cases hb2 : tag b = 2
          · simp only [f, ha2, hb2, ↓reduceIte] at hab
            exact (by decide : ∀ a b : Fin 9, tag a = 2 → tag b = 2 → idx a = idx b → a = b) a b ha2 hb2 (hxinj hab)
          · simp only [f, ha2, hb2, hb0, ↓reduceIte] at hab; exact absurd hab (hXY_ne _ _)
          · simp only [f, ha2, hb2, ha0, ↓reduceIte] at hab; exact absurd hab.symm (hXY_ne _ _)
          · simp only [f, ha0, hb0, ha2, hb2, ↓reduceIte] at hab
            exact (by decide : ∀ a b : Fin 9, tag a ≠ 0 → tag b ≠ 0 → tag a ≠ 2 → tag b ≠ 2 → idx a = idx b → a = b) a b ha0 hb0 ha2 hb2 (hyinj hab)
      · intro k; fin_cases k <;> dsimp [f, tag, idx]
        · rw [hx0]; exact hvx₀
        · exact hXY _ (hxmem 0) _ (hymem 1)
        · exact (hXY _ (hxmem 1) _ (hymem 1)).symm
        · exact hXY _ (hxmem 1) _ (hymem 2)
        · exact (hXY _ (hxmem 2) _ (hymem 2)).symm
        · exact hXY _ (hxmem 2) _ (hymem 3)
        · exact (hXY _ (hxmem 3) _ (hymem 3)).symm
        · exact hXY _ (hxmem 3) _ (hymem 0)
        · rw [hy0]; exact hvy₀.symm
    · -- (iii) No adjacent u, v outside X ∪ Y both have ≥ 2 neighbors in Y:
      -- 9-cycle u - v - yf 1 - xf 0 - yf 2 - xf 1 - yf 3 - xf 2 - yf 0
      intro u v huX huY hvX hvY hu2 hv2 huv
      have hne_uv : u ≠ v := fun h => G.loopless.irrefl _ (h ▸ huv)
      obtain ⟨y₀, hy₀_f⟩ := Finset.card_pos.mp (by omega : 0 < (Y.filter (G.Adj u)).card)
      have hy₀ : y₀ ∈ Y := (Finset.mem_filter.mp hy₀_f).1
      have huy₀ : G.Adj u y₀ := (Finset.mem_filter.mp hy₀_f).2
      have hv_other : ((Y.filter (G.Adj v)).erase y₀).Nonempty := by
        apply Finset.card_pos.mp
        by_cases hmem : y₀ ∈ Y.filter (G.Adj v)
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨y₁, hy₁_e⟩ := hv_other
      have hy₁_ne : y₁ ≠ y₀ := (Finset.mem_erase.mp hy₁_e).1
      have hy₁_f : y₁ ∈ Y.filter (G.Adj v) := Finset.mem_of_mem_erase hy₁_e
      have hy₁ : y₁ ∈ Y := (Finset.mem_filter.mp hy₁_f).1
      have hvy₁ : G.Adj v y₁ := (Finset.mem_filter.mp hy₁_f).2
      obtain ⟨yf, hyinj, hymem, hy0, hy1⟩ := exists_five_with_two hY5 hy₀ hy₁ hy₁_ne.symm
      obtain ⟨xf, hxinj, hxmem⟩ := exists_five_elems hX5
      apply hno9
      let tag : Fin 9 → Fin 4 := ![0, 1, 3, 2, 3, 2, 3, 2, 3]
      let idx : Fin 9 → Fin 5 := ![0, 0, 1, 0, 2, 1, 3, 2, 0]
      let f : Fin 9 → V := fun k =>
        match tag k with
        | 0 => u
        | 1 => v
        | 2 => xf (idx k)
        | 3 => yf (idx k)
      apply mkCopyCycle9 f
      · exact inj_tagged_cycle9 hdXY hxinj hyinj hxmem hymem huX huY hvX hvY hne_uv tag idx (by decide)
      · intro k; fin_cases k <;> dsimp [f, tag, idx]
        · exact huv
        · rw [hy1]; exact hvy₁
        · exact (hXY _ (hxmem 0) _ (hymem 1)).symm
        · exact hXY _ (hxmem 0) _ (hymem 2)
        · exact (hXY _ (hxmem 1) _ (hymem 2)).symm
        · exact hXY _ (hxmem 1) _ (hymem 3)
        · exact (hXY _ (hxmem 2) _ (hymem 3)).symm
        · exact hXY _ (hxmem 2) _ (hymem 0)
        · rw [hy0]; exact huy₀.symm
  obtain ⟨hAind, hnoBoth, hAext⟩ := hside A B hA5 hB5 hdisj hK55
  obtain ⟨hBind, _, hBext⟩ := hside B A hB5 hA5 hdisj.symm (fun b hb a ha => (hK55 a ha b hb).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    rcases hvA with hvA | ⟨hvNA, hvNB, hB2⟩
    · rcases hvB with hvB | ⟨hvNA', _, _⟩
      · exact Finset.disjoint_left.mp hdisj hvA hvB
      · exact hvNA' hvA
    · rcases hvB with hvB | ⟨_, _, hA2⟩
      · exact hvNB hvB
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj v)).card)
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj v)).card)
        exact hnoBoth v hvNA hvNB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  · intro u hu v hv huv
    simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with huA | ⟨huNA, huNB, huB2⟩
    · rcases hv with hvA | ⟨hvNA, hvNB, hvB2⟩
      · exact hAind u huA v hvA huv
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj v)).card)
        exact hnoBoth v hvNA hvNB u huA b (Finset.mem_filter.mp hb).1 ⟨huv.symm, (Finset.mem_filter.mp hb).2⟩
    · rcases hv with hvA | ⟨hvNA, hvNB, hvB2⟩
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj u)).card)
        exact hnoBoth u huNA huNB v hvA b (Finset.mem_filter.mp hb).1 ⟨huv, (Finset.mem_filter.mp hb).2⟩
      · exact hAext u v huNA huNB hvNA hvNB huB2 hvB2 huv
  · intro u hu v hv huv
    simp only [B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with huB | ⟨huNA, huNB, huA2⟩
    · rcases hv with hvB | ⟨hvNA, hvNB, hvA2⟩
      · exact hBind u huB v hvB huv
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj v)).card)
        exact hnoBoth v hvNA hvNB a (Finset.mem_filter.mp ha).1 u huB ⟨(Finset.mem_filter.mp ha).2, huv.symm⟩
    · rcases hv with hvB | ⟨hvNA, hvNB, hvA2⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj u)).card)
        exact hnoBoth u huNA huNB a (Finset.mem_filter.mp ha).1 v hvB ⟨(Finset.mem_filter.mp ha).2, huv⟩
      · exact hBext u v huNB huNA hvNB hvNA huA2 hvA2 huv

/-- **Corollary 3C (Branch A Bound on `Fin 33` Under `R(C_9, C_9) ≤ 17`):** -/
theorem astra_k55_outside_vertex_33
    (c : Fin 3 → SimpleGraph (Fin 33))
    (hcov : ∀ u v : Fin 33, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hno9 : ∀ i : Fin 3, ¬ (cycleGraph 9 ⊑ c i))
    (hR99 : ∀ H : SimpleGraph (Fin 17), cycleGraph 9 ⊑ H ∨ cycleGraph 9 ⊑ Hᶜ)
    [DecidableRel (c 0).Adj]
    {A B : Finset (Fin 33)} (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hdisj : Disjoint A B) (hK55 : ∀ a ∈ A, ∀ b ∈ B, (c 0).Adj a b) :
    let A' := A ∪ Finset.univ.filter (fun v : Fin 33 => v ∉ A ∧ v ∉ B ∧ 2 ≤ (B.filter ((c 0).Adj v)).card)
    let B' := B ∪ Finset.univ.filter (fun v : Fin 33 => v ∉ A ∧ v ∉ B ∧ 2 ≤ (A.filter ((c 0).Adj v)).card)
    A'.card ≤ 16 ∧ B'.card ≤ 16 ∧
    ∃ w : Fin 33, w ∉ A' ∧ w ∉ B' ∧
      (A.filter ((c 0).Adj w)).card ≤ 1 ∧ (B.filter ((c 0).Adj w)).card ≤ 1 := by
  intro A' B'
  obtain ⟨hdisj', hA'ind, hB'ind⟩ := astra_k55_stability (hno9 0) hA5 hB5 hdisj hK55
  have hind_le16 : ∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ (c 0).Adj u v) → S.card ≤ 16 := by
    intro S hSind
    by_contra hgt
    have h17 : 17 ≤ S.card := by omega
    obtain ⟨T, hTS, hT17⟩ := Finset.exists_subset_card_eq h17
    have heq : Fintype.card {x // x ∈ T} = 17 := by simpa using hT17
    let e : Fin 17 ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq heq).symm
    let H : SimpleGraph (Fin 17) := (c 1).comap (fun i => (e i).val)
    rcases hR99 H with h1 | h2
    · rcases h1 with ⟨φ1⟩
      apply hno9 1
      exact ⟨⟨⟨fun k => (e (φ1 k)).val, fun {a b} hab => φ1.toHom.map_rel hab⟩,
        fun a b h => φ1.injective (e.injective (Subtype.ext h))⟩⟩
    · rcases h2 with ⟨φ2⟩
      apply hno9 2
      refine ⟨⟨⟨fun k => (e (φ2 k)).val, fun {a b} hab => ?_⟩,
        fun a b h => φ2.injective (e.injective (Subtype.ext h))⟩⟩
      have hcomp := φ2.toHom.map_rel hab
      rw [SimpleGraph.compl_adj] at hcomp
      have hne_v : (e (φ2 a)).val ≠ (e (φ2 b)).val := fun h => hcomp.1 (e.injective (Subtype.ext h))
      obtain ⟨i, hi⟩ := hcov _ _ hne_v
      fin_cases i
      · exact absurd hi (hSind _ (hTS (e (φ2 a)).2) _ (hTS (e (φ2 b)).2))
      · exact absurd hi hcomp.2
      · exact hi
  have hA16 : A'.card ≤ 16 := hind_le16 A' hA'ind
  have hB16 : B'.card ≤ 16 := hind_le16 B' hB'ind
  have hunion : (A' ∪ B').card ≤ 32 := by
    rw [Finset.card_union_of_disjoint hdisj']
    exact Nat.add_le_add hA16 hB16
  have hex : ∃ w : Fin 33, w ∉ A' ∪ B' := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin 33)) ⊆ A' ∪ B' := fun w _ => hno w
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨w, hw⟩ := hex
  rw [Finset.mem_union, not_or] at hw
  have hwNA : w ∉ A := fun h => hw.1 (Finset.mem_union_left _ h)
  have hwNB : w ∉ B := fun h => hw.2 (Finset.mem_union_left _ h)
  have hAw : (A.filter ((c 0).Adj w)).card ≤ 1 := by
    by_contra h2
    exact hw.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwNA, hwNB, by omega⟩))
  have hBw : (B.filter ((c 0).Adj w)).card ≤ 1 := by
    by_contra h2
    exact hw.1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwNA, hwNB, by omega⟩))
  exact ⟨hA16, hB16, w, hw.1, hw.2, hAw, hBw⟩


end R3C9Thm3
