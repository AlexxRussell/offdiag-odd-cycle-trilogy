module

public import Mathlib
public import OffDiagTrilogy.ErdosGallaiC9
public import OffDiagTrilogy.AstraThm2
public import OffDiagTrilogy.AstraThm3
public import OffDiagTrilogy.AstraBranchA173
public import OffDiagTrilogy.RemainderTableF0

@[expose] public section

/-!
# Unconditional Stock Lean 4.33.1 Formalization of Piece 3 (`R_3(C_9) = 33`)

Discharges the remaining `hF` hypothesis of `AstraBranchA173.lean` completely unconditionally:
1. `c10_internal_le_24_of_k55_free`: every `C_10` in a `C_9`-free, `K_{5,5}`-free graph has
   `orderedEdgesIn H C ≤ 48` (i.e. `e(H[C]) ≤ 24`).
2. `f0_bound_22_23_k55_free`: every `C_9`-free, `K_{5,5}`-free graph on `n ∈ {22, 23}` vertices
   satisfies `H.edgeFinset.card ≤ Ftable n` (`116` for `22`, `124` for `23`).
3. `piece3_dense_bipartite_le_173_uncond`: **Theorem 7.3 (100% Unconditional)** — every
   `C_9`-free graph on `Fin 33` with `α(G) ≤ 12` containing two disjoint independent `5`-sets
   with `≥ 22` cross-edges satisfies **`G.edgeFinset.card ≤ 173`**!
4. `piece3_k55_le_173_uncond`: **Corollary** — every `C_9`-free graph on `Fin 33` with
   `α(G) ≤ 12` containing a `K_{5,5}` subgraph satisfies **`G.edgeFinset.card ≤ 173`**!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace R3C9Piece3

open SimpleGraph R3C9BranchA R3C9RemainderF0

/-- A graph `H` contains a `K_{5,5}` subgraph. -/
def HasK55 {W : Type} [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∃ A B : Finset W, Disjoint A B ∧ A.card = 5 ∧ B.card = 5 ∧ ∀ a ∈ A, ∀ b ∈ B, H.Adj a b

/-- Helper: `orderedEdgesIn` on `Finset.univ.image φ` equals the filtered `Fin 10 × Fin 10` count. -/
private lemma orderedEdgesIn_c10_eq {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (φ : (cycleGraph 10).Copy H) :
    orderedEdgesIn H (Finset.univ.image φ) =
    (Finset.univ.filter (fun p : Fin 10 × Fin 10 => H.Adj (φ p.1) (φ p.2))).card := by
  let f : Fin 10 × Fin 10 → W × W := fun p => (φ p.1, φ p.2)
  have hf : Function.Injective f := fun p1 p2 h =>
    Prod.ext (φ.injective (Prod.mk.inj h).1) (φ.injective (Prod.mk.inj h).2)
  have heq : ((Finset.univ.image φ) ×ˢ (Finset.univ.image φ)).filter (fun q => H.Adj q.1 q.2) =
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 => H.Adj (φ p.1) (φ p.2))).image f := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, hadj⟩; exact ⟨(i, j), hadj, rfl⟩
    · rintro ⟨⟨i, j⟩, hadj, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, hadj⟩
  unfold orderedEdgesIn
  rw [heq, Finset.card_image_of_injective _ hf]

/-- **10-line chord bound (`c10_internal_le_24_of_k55_free`):**
    Any `C_10` in a `C_9`-free, `K_{5,5}`-free graph has at most `24` internal edges
    (`orderedEdgesIn H C ≤ 48`). -/
theorem c10_internal_le_24_of_k55_free {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (hnoK55 : ¬ HasK55 H)
    (φ : (cycleGraph 10).Copy H) :
    orderedEdgesIn H (Finset.univ.image φ) ≤ 48 := by
  rw [orderedEdgesIn_c10_eq]
  set E := Finset.univ.filter (fun p : Fin 10 × Fin 10 => H.Adj (φ p.1) (φ p.2)) with hE_def
  have hstep : ∀ i : Fin 10, H.Adj (φ i) (φ (i + 1)) := fun i =>
    φ.toHom.map_rel (R3C9Thm3.cycleGraph10_step i)
  -- No sep-2 chords (from AstraThm3)
  have hno2 : ∀ i : Fin 10, ¬ H.Adj (φ i) (φ (i + 2)) := R3C9Thm3.c10_no_sep2_chord hno9 φ
  -- Sep-4 chord `j — j+4` is incompatible with sep-3 chord `j+2 — j+5` (gives C_9 missing j+1)
  have hno_s4_s3 : ∀ j : Fin 10, ¬ (H.Adj (φ j) (φ (j + 4)) ∧ H.Adj (φ (j + 2)) (φ (j + 5))) := by
    intro j ⟨h1, h2⟩; apply hno9
    let off : Fin 9 → Fin 10 := ![0, 4, 3, 2, 5, 6, 7, 8, 9]
    apply R3C9Thm3.mkCopyCycle9 (fun k => φ (j + off k))
    · intro a b hab
      have h := add_left_cancel (φ.injective hab)
      exact (by decide : Function.Injective off) h
    · intro k; fin_cases k <;> dsimp [off]
      · simpa using h1
      · rw [(by decide : ∀ x : Fin 10, x + 4 = (x + 3) + 1) j]; exact (hstep (j + 3)).symm
      · rw [(by decide : ∀ x : Fin 10, x + 3 = (x + 2) + 1) j]; exact (hstep (j + 2)).symm
      · exact h2
      · rw [(by decide : ∀ x : Fin 10, x + 6 = (x + 5) + 1) j]; exact hstep (j + 5)
      · rw [(by decide : ∀ x : Fin 10, x + 7 = (x + 6) + 1) j]; exact hstep (j + 6)
      · rw [(by decide : ∀ x : Fin 10, x + 8 = (x + 7) + 1) j]; exact hstep (j + 7)
      · rw [(by decide : ∀ x : Fin 10, x + 9 = (x + 8) + 1) j]; exact hstep (j + 8)
      · rw [(by decide : ∀ x : Fin 10, x + 0 = (x + 9) + 1) j]; exact hstep (j + 9)
  -- Sep-4 chord `j — j+4` is incompatible with antipodal chord `j+1 — j+6` (gives C_9 missing j+5)
  have hno_s4_anti : ∀ j : Fin 10, ¬ (H.Adj (φ j) (φ (j + 4)) ∧ H.Adj (φ (j + 1)) (φ (j + 6))) := by
    intro j ⟨h1, h2⟩; apply hno9
    let off : Fin 9 → Fin 10 := ![0, 4, 3, 2, 1, 6, 7, 8, 9]
    apply R3C9Thm3.mkCopyCycle9 (fun k => φ (j + off k))
    · intro a b hab
      have h := add_left_cancel (φ.injective hab)
      exact (by decide : Function.Injective off) h
    · intro k; fin_cases k <;> dsimp [off]
      · simpa using h1
      · rw [(by decide : ∀ x : Fin 10, x + 4 = (x + 3) + 1) j]; exact (hstep (j + 3)).symm
      · rw [(by decide : ∀ x : Fin 10, x + 3 = (x + 2) + 1) j]; exact (hstep (j + 2)).symm
      · rw [(by decide : ∀ x : Fin 10, x + 2 = (x + 1) + 1) j]; exact (hstep (j + 1)).symm
      · exact h2
      · rw [(by decide : ∀ x : Fin 10, x + 7 = (x + 6) + 1) j]; exact hstep (j + 6)
      · rw [(by decide : ∀ x : Fin 10, x + 8 = (x + 7) + 1) j]; exact hstep (j + 7)
      · rw [(by decide : ∀ x : Fin 10, x + 9 = (x + 8) + 1) j]; exact hstep (j + 8)
      · rw [(by decide : ∀ x : Fin 10, x + 0 = (x + 9) + 1) j]; exact hstep (j + 9)
  by_cases hs4 : ∃ j : Fin 10, H.Adj (φ j) (φ (j + 4))
  · -- Case A: at least one sep-4 chord exists ⇒ cycle ≤ 20, sep3+sep4 ≤ 20, antipodal ≤ 8 ⇒ total ≤ 48!
    obtain ⟨j0, hj0⟩ := hs4
    let E1 := E.filter (fun p => p.2 - p.1 = 1 ∨ p.2 - p.1 = 9)
    let E34f := E.filter (fun p => p.2 - p.1 = 3 ∨ p.2 - p.1 = 4)
    let E34b := E.filter (fun p => p.2 - p.1 = 6 ∨ p.2 - p.1 = 7)
    let E5 := E.filter (fun p => p.2 - p.1 = 5)
    have hEsub : E ⊆ E1 ∪ E34f ∪ E34b ∪ E5 := by
      intro p hp
      have hadj := (Finset.mem_filter.mp hp).2
      have hne0 : p.2 - p.1 ≠ 0 := fun h => H.loopless.irrefl (φ p.1) (by
        have : p.2 = p.1 := sub_eq_zero.mp h; rwa [this] at hadj)
      have hne2 : p.2 - p.1 ≠ 2 := fun h => hno2 p.1 (by
        have : p.2 = p.1 + 2 := eq_add_of_sub_eq' h; rwa [← this])
      have hne8 : p.2 - p.1 ≠ 8 := fun h => hno2 p.2 (by
        have hsub : ∀ a b : Fin 10, b - a = 8 → a = b + 2 := by decide
        rw [← hsub p.1 p.2 h]; exact hadj.symm)
      have hcases : ∀ d : Fin 10, d ≠ 0 → d ≠ 2 → d ≠ 8 →
          (d = 1 ∨ d = 9) ∨ (d = 3 ∨ d = 4) ∨ (d = 6 ∨ d = 7) ∨ d = 5 := by decide
      rcases hcases (p.2 - p.1) hne0 hne2 hne8 with h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hE1_le : E1.card ≤ 20 := by
      have hsub : E1 ⊆ Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.2 - p.1 = 1 ∨ p.2 - p.1 = 9) :=
        fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      exact (Finset.card_le_card hsub).trans (by decide)
    have hE34f_le : E34f.card ≤ 10 := by
      -- Map `(j, j+4) ↦ j` and `(j+2, j+5) ↦ j`; injective by `hno_s4_s3`!
      let f : Fin 10 × Fin 10 → Fin 10 := fun p => if p.2 - p.1 = 4 then p.1 else p.1 - 2
      have hinj : Set.InjOn f (E34f : Set (Fin 10 × Fin 10)) := by
        intro p hp q hq hf
        have hpE := (Finset.mem_filter.mp hp).1; have hp34 := (Finset.mem_filter.mp hp).2
        have hqE := (Finset.mem_filter.mp hq).1; have hq34 := (Finset.mem_filter.mp hq).2
        have hpA := (Finset.mem_filter.mp hpE).2; have hqA := (Finset.mem_filter.mp hqE).2
        dsimp only [f] at hf
        split_ifs at hf with h4p h4q h4q
        · have h1 : p.1 = q.1 := hf
          have h2 : p.2 = q.2 := by
            have := eq_add_of_sub_eq' h4p; have := eq_add_of_sub_eq' h4q; rw [← h1] at *; omega
          exact Prod.ext h1 h2
        · exfalso
          have hq3 : q.2 - q.1 = 3 := hq34.resolve_right h4q
          have hp2 : p.2 = p.1 + 4 := eq_add_of_sub_eq' h4p
          have hq1 : q.1 = p.1 + 2 := by
            have := congrArg (· + 2) hf; simpa [sub_add_cancel] using this.symm
          have hq2 : q.2 = p.1 + 5 := by
            have h1 : q.2 = q.1 + 3 := eq_add_of_sub_eq' hq3
            rw [h1, hq1]; exact (by decide : ∀ x : Fin 10, x + 2 + 3 = x + 5) p.1
          exact hno_s4_s3 p.1 ⟨hp2 ▸ hpA, hq1 ▸ hq2 ▸ hqA⟩
        · exfalso
          have hp3 : p.2 - p.1 = 3 := hp34.resolve_right h4p
          have hq2 : q.2 = q.1 + 4 := eq_add_of_sub_eq' h4q
          have hp1 : p.1 = q.1 + 2 := by
            have := congrArg (· + 2) hf; simpa [sub_add_cancel] using this
          have hp2 : p.2 = q.1 + 5 := by
            have h1 : p.2 = p.1 + 3 := eq_add_of_sub_eq' hp3
            rw [h1, hp1]; exact (by decide : ∀ x : Fin 10, x + 2 + 3 = x + 5) q.1
          exact hno_s4_s3 q.1 ⟨hq2 ▸ hqA, hp1 ▸ hp2 ▸ hpA⟩
        · have hp3 : p.2 - p.1 = 3 := hp34.resolve_right h4p
          have hq3 : q.2 - q.1 = 3 := hq34.resolve_right h4q
          have h1 : p.1 = q.1 := by
            have := congrArg (· + 2) hf; simpa [sub_add_cancel] using this
          have h2 : p.2 = q.2 := by
            have h1' := eq_add_of_sub_eq' hp3; have h2' := eq_add_of_sub_eq' hq3
            rw [h1', h2', h1]
          exact Prod.ext h1 h2
      calc E34f.card = (E34f.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 10 := by decide
    have hE34b_le : E34b.card ≤ 10 := by
      have hcard_eq : E34b.card = E34f.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          have hpE := (Finset.mem_filter.mp hp).1; have hp67 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpE).2.symm⟩, ?_⟩
          have hneg : ∀ d : Fin 10, d = 6 ∨ d = 7 → -d = 3 ∨ -d = 4 := by decide
          simpa [neg_sub] using hneg (p.2 - p.1) hp67
        · intro p1 _ p2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro q hq
          have hqE := (Finset.mem_filter.mp hq).1; have hq34 := (Finset.mem_filter.mp hq).2
          refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hqE).2.symm⟩, ?_⟩, rfl⟩
          have hneg : ∀ d : Fin 10, d = 3 ∨ d = 4 → -d = 6 ∨ -d = 7 := by decide
          simpa [neg_sub] using hneg (q.2 - q.1) hq34
      omega
    have hE5_le : E5.card ≤ 8 := by
      let U5 : Finset (Fin 10 × Fin 10) := Finset.univ.filter (fun p => p.2 - p.1 = 5)
      have hsub : E5 ⊆ (U5.erase (j0 + 1, j0 + 6)).erase (j0 + 6, j0 + 1) := by
        intro p hp
        have hpE := (Finset.mem_filter.mp hp).1; have hp5 := (Finset.mem_filter.mp hp).2
        have hadj := (Finset.mem_filter.mp hpE).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩⟩⟩
        · intro heq; subst heq; exact hno_s4_anti j0 ⟨hj0, hadj.symm⟩
        · intro heq; subst heq; exact hno_s4_anti j0 ⟨hj0, hadj⟩
      have hmem1 : (j0 + 1, j0 + 6) ∈ U5 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : ∀ x : Fin 10, x + 6 - (x + 1) = 5) j0⟩
      have hne12 : (j0 + 6, j0 + 1) ≠ (j0 + 1, j0 + 6) := by
        intro h; have h1 := (Prod.mk.inj h).1
        have : (6 : Fin 10) = 1 := add_left_cancel h1
        exact absurd this (by decide)
      have hmem2 : (j0 + 6, j0 + 1) ∈ U5.erase (j0 + 1, j0 + 6) :=
        Finset.mem_erase.mpr ⟨hne12, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (by decide : ∀ x : Fin 10, x + 1 - (x + 6) = 5) j0⟩⟩
      have hU5 : U5.card = 10 := by decide
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, hU5] at h1
      exact h1
    have h1 := Finset.card_le_card hEsub
    have h2 := Finset.card_union_le (E1 ∪ E34f ∪ E34b) E5
    have h3 := Finset.card_union_le (E1 ∪ E34f) E34b
    have h4 := Finset.card_union_le E1 E34f
    omega
  · -- Case B: NO sep-4 chords exist ⇒ every edge is opposite-parity (≤ 50), and not all 50 (no K_{5,5})!
    push Not at hs4
    let Opp : Finset (Fin 10 × Fin 10) := Finset.univ.filter (fun p => p.1.val % 2 ≠ p.2.val % 2)
    have hEsub : E ⊆ Opp := by
      intro p hp
      have hadj := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hpar => ?_⟩
      have hdiff : ∀ u v : Fin 10, u.val % 2 = v.val % 2 →
          u = v ∨ v = u + 2 ∨ u = v + 2 ∨ v = u + 4 ∨ u = v + 4 := by decide
      rcases hdiff p.1 p.2 hpar with h | h | h | h | h
      · exact H.loopless.irrefl _ (h ▸ hadj)
      · exact hno2 p.1 (h ▸ hadj)
      · exact hno2 p.2 (h ▸ hadj.symm)
      · exact hs4 p.1 (h ▸ hadj)
      · exact hs4 p.2 (h ▸ hadj.symm)
    have hmiss : ∃ a b : Fin 10, a.val % 2 = 0 ∧ b.val % 2 = 1 ∧ ¬ H.Adj (φ a) (φ b) := by
      by_contra hall; push Not at hall
      apply hnoK55
      refine ⟨R3C9Thm3.evenFin10.image φ, R3C9Thm3.oddFin10.image φ, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hx2
        have hab := φ.injective heq
        have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
        rw [hab] at h2; omega
      · rw [Finset.card_image_of_injective (f := (φ : Fin 10 → W)) _ (fun x y h => φ.injective h)]; decide
      · rw [Finset.card_image_of_injective (f := (φ : Fin 10 → W)) _ (fun x y h => φ.injective h)]; decide
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hall a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    obtain ⟨a, b, ha, hb, hnab⟩ := hmiss
    have hsub2 : E ⊆ (Opp.erase (a, b)).erase (b, a) := by
      intro p hp
      have hadj := (Finset.mem_filter.mp hp).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hEsub hp⟩⟩
      · intro heq; subst heq; exact hnab hadj.symm
      · intro heq; subst heq; exact hnab hadj
    have hmem1 : (a, b) ∈ Opp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    have hne : (b, a) ≠ (a, b) := fun h => by have := (Prod.mk.inj h).1; rw [this] at hb; omega
    have hmem2 : (b, a) ∈ Opp.erase (a, b) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have hOpp : Opp.card = 50 := by decide
    have h1 := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, hOpp] at h1
    exact h1

/-- Helper: `orderedEdgesIn H Finset.univ = 2 * H.edgeFinset.card`. -/
private lemma two_mul_edgeFinset_eq_ord {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card = orderedEdgesIn H Finset.univ := by
  have h1 : (Finset.univ.filter (fun p : W × W => H.Adj p.1 p.2)).card = 2 * H.edgeFinset.card := by
    have := SimpleGraph.sum_degrees_eq_twice_card_edges H
    rw [← this]
    have hcard : (Finset.univ.filter (fun p : W × W => H.Adj p.1 p.2)).card =
        ∑ v : W, (Finset.univ.filter (fun w : W => H.Adj v w)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg Sigma.fst heq) (by cases p1; cases p2; simp_all)
      · intro q hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩, rfl⟩
    rw [hcard]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← H.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [H.mem_neighborFinset]
  unfold orderedEdgesIn
  have hprod : (Finset.univ : Finset W) ×ˢ (Finset.univ : Finset W) = Finset.univ := Finset.univ_product_univ
  rw [hprod, h1]

/-- Helper: `orderedEdgesIn H S = 2 * (H.induce S).edgeFinset.card`. -/
private lemma orderedEdgesIn_eq_two_mul_ind {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    orderedEdgesIn H S = 2 * (H.induce (S : Set W)).edgeFinset.card := by
  rw [two_mul_edgeFinset_eq_ord (H.induce (S : Set W))]
  unfold orderedEdgesIn
  refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
      ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (congrArg Subtype.val (Prod.mk.inj heq).1) (congrArg Subtype.val (Prod.mk.inj heq).2)
  · intro q hq
    exact ⟨(q.1.val, q.2.val), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩,
      (Finset.mem_filter.mp hq).2⟩, by ext <;> rfl⟩

/-- Helper: disjoint union decomposition of `orderedEdgesIn`. -/
private lemma orderedEdgesIn_union_disj' {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {S T : Finset W} (hdisj : Disjoint S T) :
    orderedEdgesIn H (S ∪ T) = orderedEdgesIn H S + orderedEdgesIn H T + 2 * crossEdges H T S := by
  unfold orderedEdgesIn crossEdges
  have h1 : ((S ∪ T) ×ˢ (S ∪ T)).filter (fun p => H.Adj p.1 p.2) =
      ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2) ∪ (T ×ˢ T).filter (fun p => H.Adj p.1 p.2)) ∪
      ((S ×ˢ T).filter (fun p => H.Adj p.1 p.2) ∪ (T ×ˢ S).filter (fun p => H.Adj p.1 p.2)) := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  rw [h1]
  have hd_ST : Disjoint ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2)) ((T ×ˢ T).filter (fun p => H.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hd_cr : Disjoint ((S ×ˢ T).filter (fun p => H.Adj p.1 p.2)) ((T ×ˢ S).filter (fun p => H.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hd_out : Disjoint
      ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2) ∪ (T ×ˢ T).filter (fun p => H.Adj p.1 p.2))
      ((S ×ˢ T).filter (fun p => H.Adj p.1 p.2) ∪ (T ×ˢ S).filter (fun p => H.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_union.mp h1 with hSS | hTT <;> rcases Finset.mem_union.mp h2 with hST | hTS
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp hSS).1).2
        (Finset.mem_product.mp (Finset.mem_filter.mp hST).1).2
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp hSS).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hTS).1).1
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp hST).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp hTT).1).1
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp hTS).1).2
        (Finset.mem_product.mp (Finset.mem_filter.mp hTT).1).2
  have hsym : ((S ×ˢ T).filter (fun p => H.Adj p.1 p.2)).card =
      ((T ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hpr).2, (Finset.mem_product.mp hpr).1⟩, hadj.symm⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro q hq
      obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hpr).2, (Finset.mem_product.mp hpr).1⟩, hadj.symm⟩, rfl⟩
  rw [Finset.card_union_of_disjoint hd_out, Finset.card_union_of_disjoint hd_ST,
      Finset.card_union_of_disjoint hd_cr, hsym]
  omega

/-- Helper: `crossEdges H R C = ∑ v ∈ R, (C.filter (H.Adj v)).card`. -/
private lemma crossEdges_eq_sum {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (R C : Finset W) :
    crossEdges H R C = ∑ v ∈ R, (C.filter (H.Adj v)).card := by
  unfold crossEdges
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hpr).1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpr).2, hadj⟩⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (congrArg Sigma.fst heq) (by cases p1; cases p2; simp_all)
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hq2C, hadj⟩ := Finset.mem_filter.mp hq2
    exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2C⟩, hadj⟩, rfl⟩

/-- Helper: `orderedEdgesIn H R ≤ R.card * (R.card - 1)`. -/
private lemma orderedEdgesIn_le_clique {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (R : Finset W) :
    orderedEdgesIn H R ≤ R.card * (R.card - 1) := by
  unfold orderedEdgesIn
  have hsub : (R ×ˢ R).filter (fun p => H.Adj p.1 p.2) ⊆ R.offDiag := by
    intro p hp
    obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_product.mp hpr).1, (Finset.mem_product.mp hpr).2,
      fun h => H.loopless.irrefl _ (h ▸ hadj)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.offDiag_card R] at hle
  calc ((R ×ˢ R).filter (fun p => H.Adj p.1 p.2)).card ≤ R.card * R.card - R.card := hle
    _ = R.card * (R.card - 1) := by rw [Nat.mul_sub_one]

/-- **Lemma 6.2d (`f0_bound_22_23_k55_free`):**
    Every `C_9`-free, `K_{5,5}`-free graph `H` on `n ∈ {22, 23}` vertices satisfies
    `H.edgeFinset.card ≤ Ftable n` (`116` for `n = 22`, `124` for `n = 23`). -/
theorem f0_bound_22_23_k55_free {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (hnoK55 : ¬ HasK55 H)
    (hn : Fintype.card W = 22 ∨ Fintype.card W = 23) :
    H.edgeFinset.card ≤ Ftable (Fintype.card W) := by
  set n := Fintype.card W with hn_def
  by_cases h10 : cycleGraph 10 ⊑ H
  · -- Case 1: `H` has a `C_10` ⇒ pick one maximizing `c10EdgeScore`
    classical
    let P : ℕ → Prop := fun s => ∃ φ : (cycleGraph 10).Copy H, R3C9Thm3.c10EdgeScore φ = s
    obtain ⟨φ0⟩ := h10
    have hle100 : ∀ ψ : (cycleGraph 10).Copy H, R3C9Thm3.c10EdgeScore ψ ≤ 100 := fun ψ => by
      unfold R3C9Thm3.c10EdgeScore
      exact (Finset.card_filter_le _ _).trans (by decide)
    have hexP : ∃ s ≤ 100, P s := ⟨R3C9Thm3.c10EdgeScore φ0, hle100 φ0, φ0, rfl⟩
    let smax := Nat.findGreatest P 100
    have hPmax : P smax := Nat.findGreatest_spec (P := P) (m := R3C9Thm3.c10EdgeScore φ0)
      (hle100 φ0) ⟨φ0, rfl⟩
    obtain ⟨φ, hφ_eq⟩ := hPmax
    have hmax : ∀ ψ : (cycleGraph 10).Copy H, R3C9Thm3.c10EdgeScore ψ ≤ R3C9Thm3.c10EdgeScore φ := by
      intro ψ; rw [hφ_eq]; exact Nat.le_findGreatest (hle100 ψ) ⟨ψ, rfl⟩
    have hdich := R3C9Thm3.astra_k55_dichotomy hno9 φ hmax
    have hext4 : ∀ x : W, (∀ j : Fin 10, φ j ≠ x) →
        (Finset.univ.filter (fun i : Fin 10 => H.Adj x (φ i))).card ≤ 4 := by
      rcases hdich with hB | hA
      · exact hB
      · exfalso; apply hnoK55
        refine ⟨R3C9Thm3.evenFin10.image φ, R3C9Thm3.oddFin10.image φ, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hx2
          have hab := φ.injective heq
          have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
          rw [hab] at h2; omega
        · rw [Finset.card_image_of_injective (f := (φ : Fin 10 → W)) _ (fun x y h => φ.injective h)]; decide
        · rw [Finset.card_image_of_injective (f := (φ : Fin 10 → W)) _ (fun x y h => φ.injective h)]; decide
        · intro x hx y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          exact hA a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    let C : Finset W := Finset.univ.image φ
    let R : Finset W := Finset.univ \ C
    have hCcard : C.card = 10 := by rw [Finset.card_image_of_injective (f := (φ : Fin 10 → W)) _ (fun x y h => φ.injective h)]; simp
    have hRcard : R.card = n - 10 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCcard]
    have hC_int : orderedEdgesIn H C ≤ 48 := c10_internal_le_24_of_k55_free H hno9 hnoK55 φ
    have hcross : crossEdges H R C ≤ 4 * R.card := by
      rw [crossEdges_eq_sum]
      calc ∑ v ∈ R, (C.filter (H.Adj v)).card
          ≤ ∑ _v ∈ R, 4 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
            have hv_ne : ∀ j : Fin 10, φ j ≠ v := fun j h => hvC (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hbij : (C.filter (H.Adj v)).card = (Finset.univ.filter (fun i : Fin 10 => H.Adj v (φ i))).card := by
              symm; refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
              · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.mp hi).2⟩
              · intro _ _ _ _ h; exact φ.injective h
              · intro w hw
                obtain ⟨hwC, hadj⟩ := Finset.mem_filter.mp hw
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
                exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
            rw [hbij]; exact hext4 v hv_ne
        _ = 4 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hno9_R : ¬ (cycleGraph 9 ⊑ H.induce (R : Set W)) := by
      rintro ⟨ψ⟩; apply hno9
      exact ⟨⟨⟨fun i => (ψ i).val, fun hab => ψ.toHom.map_rel hab⟩, fun a b h => ψ.injective (Subtype.ext h)⟩⟩
    have hR_bound : (H.induce (R : Set W)).edgeFinset.card ≤ Ftable (n - 10) :=
      f0_bound_11_to_21 (n - 10) {x // x ∈ (R : Set W)} (H.induce (R : Set W))
        (by simp [hRcard]) (by omega) (by omega) hno9_R
    have hR_ord : orderedEdgesIn H R ≤ 2 * Ftable (n - 10) := by
      rw [orderedEdgesIn_eq_two_mul_ind]; omega
    have hunion : C ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdec := orderedEdgesIn_union_disj' H (S := C) (T := R) Finset.disjoint_sdiff
    rw [hunion] at hdec
    have h2e := two_mul_edgeFinset_eq_ord H
    rcases hn with h22 | h23
    · have h1 : Ftable 12 = 44 := by decide
      have h2 : Ftable 22 = 116 := by decide
      rw [h22] at hRcard hR_ord ⊢; norm_num at hRcard hR_ord; rw [h1] at hR_ord; rw [h2]; omega
    · have h1 : Ftable 13 = 48 := by decide
      have h2 : Ftable 23 = 124 := by decide
      rw [h23] at hRcard hR_ord ⊢; norm_num at hRcard hR_ord; rw [h1] at hR_ord; rw [h2]; omega
  · -- Case 2: `H` has NO `C_10` (and no `C_9`)
    by_cases hex : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ H
    · classical
      let ℓ := Nat.find hex
      have hℓ_spec := Nat.find_spec hex
      have hℓ_min : ∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ H) := fun k hk hlt hc =>
        Nat.find_min hex hlt ⟨hk, hc⟩
      have hℓ11 : 11 ≤ ℓ := by
        by_contra hlt
        have : ℓ = 9 ∨ ℓ = 10 := by omega
        rcases this with h9 | h10'
        · exact hno9 (h9 ▸ hℓ_spec.2)
        · exact h10 (h10' ▸ hℓ_spec.2)
      obtain ⟨φ⟩ := hℓ_spec.2
      have hℓ_le_n : ℓ ≤ n := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective (fun i : Fin ℓ => φ i) φ.injective
      let C : Finset W := Finset.univ.image φ
      let R : Finset W := Finset.univ \ C
      have hCcard : C.card = ℓ := by rw [Finset.card_image_of_injective (f := (φ : Fin ℓ → W)) _ (fun x y h => φ.injective h)]; simp; rfl
      have hRcard : R.card = n - ℓ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCcard]
      have hcross : crossEdges H R C ≤ 3 * R.card := by
        rw [crossEdges_eq_sum]
        calc ∑ v ∈ R, (C.filter (H.Adj v)).card
            ≤ ∑ _v ∈ R, 3 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
              have hv_ne : ∀ j : Fin ℓ, φ j ≠ v := fun j h => hvC (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
              have hbij : (C.filter (H.Adj v)).card = (Finset.univ.filter (fun i : Fin ℓ => H.Adj v (φ i))).card := by
                symm; refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
                · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.mp hi).2⟩
                · intro _ _ _ _ h; exact φ.injective h
                · intro w hw
                  obtain ⟨hwC, hadj⟩ := Finset.mem_filter.mp hw
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
                  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
              rw [hbij]
              exact (R3C9Thm2.ext_deg_le_three_on_shortest_long_cycle hℓ11 hℓ_min φ hv_ne).1
          _ = 3 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hunion : C ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdec := orderedEdgesIn_union_disj' H (S := C) (T := R) Finset.disjoint_sdiff
      rw [hunion] at hdec
      have h2e := two_mul_edgeFinset_eq_ord H
      by_cases hℓ15 : 15 ≤ ℓ
      · -- Chordless `ℓ ≥ 15`: `orderedEdgesIn H C ≤ 2 * ℓ`!
        have hC_int : orderedEdgesIn H C ≤ 2 * ℓ := by
          have hb := R3C9Thm2.shortest_long_cycle_internal_bound hℓ11 hℓ_min φ
          have hif : (if ℓ = 11 then 21 else if ℓ = 12 then 20 else if ℓ = 13 then 19 else if ℓ = 14 then 17 else ℓ) = ℓ := by
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hif] at hb
          exact hb.1
        have hR_cl := orderedEdgesIn_le_clique H R
        have hR_le8 : R.card ≤ 8 := by omega
        have hR_sq : R.card * (R.card - 1) ≤ 56 := Nat.mul_le_mul hR_le8 (by omega : R.card - 1 ≤ 7)
        rcases hn with h22 | h23
        · have hF22 : Ftable 22 = 116 := by decide
          rw [h22, hF22]; omega
        · have hF23 : Ftable 23 = 124 := by decide
          rw [h23, hF23]; omega
      · -- `11 ≤ ℓ ≤ 14`: use `shortest_cycle_internal_le_sq_div_4` + `f0_bound_11_to_21` / clique!
        have hC_sq : 2 * orderedEdgesIn H C ≤ ℓ * ℓ :=
          shortest_cycle_internal_le_sq_div_4 (by omega : 10 ≤ ℓ) (hℓ_min (ℓ - 1) (by omega) (by omega)) φ
        have hno9_R : ¬ (cycleGraph 9 ⊑ H.induce (R : Set W)) := by
          rintro ⟨ψ⟩; apply hno9
          exact ⟨⟨⟨fun i => (ψ i).val, fun hab => ψ.toHom.map_rel hab⟩, fun a b h => ψ.injective (Subtype.ext h)⟩⟩
        have hR_cl := orderedEdgesIn_le_clique H R
        rcases hn with h22 | h23
        · have hF22 : Ftable 22 = 116 := by decide
          rw [h22, hF22]
          have hcases : ℓ = 11 ∨ ℓ = 12 ∨ ℓ = 13 ∨ ℓ = 14 := by omega
          rcases hcases with h11 | h12 | h13 | h14
          · have hRb := f0_bound_11_to_21 11 {x // x ∈ (R : Set W)} (H.induce (R : Set W))
              (by simp [hRcard, h22, h11]) (by omega) (by omega) hno9_R
            have hR_ord : orderedEdgesIn H R ≤ 80 := by
              rw [orderedEdgesIn_eq_two_mul_ind]
              have hF11 : Ftable 11 = 40 := by decide
              omega
            have hsq : ℓ * ℓ = 121 := by rw [h11]
            omega
          · have hsq : ℓ * ℓ = 144 := by rw [h12]
            have hRc : R.card = 10 := by omega
            rw [hRc] at hR_cl; norm_num at hR_cl; omega
          · have hsq : ℓ * ℓ = 169 := by rw [h13]
            have hRc : R.card = 9 := by omega
            rw [hRc] at hR_cl; norm_num at hR_cl; omega
          · have hsq : ℓ * ℓ = 196 := by rw [h14]
            have hRc : R.card = 8 := by omega
            rw [hRc] at hR_cl; norm_num at hR_cl; omega
        · have hF23 : Ftable 23 = 124 := by decide
          rw [h23, hF23]
          have hcases : ℓ = 11 ∨ ℓ = 12 ∨ ℓ = 13 ∨ ℓ = 14 := by omega
          rcases hcases with h11 | h12 | h13 | h14
          · have hRb := f0_bound_11_to_21 12 {x // x ∈ (R : Set W)} (H.induce (R : Set W))
              (by simp [hRcard, h23, h11]) (by omega) (by omega) hno9_R
            have hR_ord : orderedEdgesIn H R ≤ 88 := by
              rw [orderedEdgesIn_eq_two_mul_ind]
              have hF12 : Ftable 12 = 44 := by decide
              omega
            have hsq : ℓ * ℓ = 121 := by rw [h11]
            omega
          · have hRb := f0_bound_11_to_21 11 {x // x ∈ (R : Set W)} (H.induce (R : Set W))
              (by simp [hRcard, h23, h12]) (by omega) (by omega) hno9_R
            have hR_ord : orderedEdgesIn H R ≤ 80 := by
              rw [orderedEdgesIn_eq_two_mul_ind]
              have hF11 : Ftable 11 = 40 := by decide
              omega
            have hsq : ℓ * ℓ = 144 := by rw [h12]
            omega
          · have hsq : ℓ * ℓ = 169 := by rw [h13]
            have hRc : R.card = 10 := by omega
            rw [hRc] at hR_cl; norm_num at hR_cl; omega
          · have hsq : ℓ * ℓ = 196 := by rw [h14]
            have hRc : R.card = 9 := by omega
            rw [hRc] at hR_cl; norm_num at hR_cl; omega
    · -- Circumference ≤ 8 ⇒ Erdős–Gallai gives `4*(n-1) ≤ 88 ≤ Ftable n`!
      have heg := R3C9ErdosGallai.erdos_gallai_c9 W H (fun k hk hc => hex ⟨k, hk, hc⟩)
      rcases hn with h22 | h23
      · have hF22 : Ftable 22 = 116 := by decide
        rw [h22, hF22]; omega
      · have hF23 : Ftable 23 = 124 := by decide
        rw [h23, hF23]; omega

/-- Predicate: `(A, B)` is a dense independent `5 + 5` bipartite seed (`≥ 22` cross-edges). -/
def DenseSeed (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj] (A B : Finset (Fin 33)) : Prop :=
  Disjoint A B ∧ A.card = 5 ∧ B.card = 5 ∧
  (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
  (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
  22 ≤ crossEdges G A B

/-- **Theorem 7.3 (100% UNCONDITIONAL PIECE 3 — `piece3_dense_bipartite_le_173_uncond`):**
    Every `C_9`-free graph `G` on `Fin 33` with `α(G) ≤ 12` containing two disjoint
    independent `5`-sets with at least `22` cross-edges satisfies **`G.edgeFinset.card ≤ 173`**! -/
theorem piece3_dense_bipartite_le_173_uncond {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    {A0 B0 : Finset (Fin 33)} (hseed0 : DenseSeed G A0 B0) :
    G.edgeFinset.card ≤ 173 := by
  have hno9_Z : ∀ Z : Finset (Fin 33), ¬ (cycleGraph 9 ⊑ G.induce (Z : Set (Fin 33))) := by
    intro Z ⟨ψ⟩; apply hno9
    exact ⟨⟨⟨fun i => (ψ i).val, fun hab => ψ.toHom.map_rel hab⟩, fun a b h => ψ.injective (Subtype.ext h)⟩⟩
  by_cases hbig : ∃ A B : Finset (Fin 33), DenseSeed G A B ∧ 12 ≤ firstExpCard G A B
  · -- Case 1: some dense seed `(A, B)` has first expansion `≥ 12` ⇒ remainder `Z.card ≤ 21`!
    obtain ⟨A, B, ⟨hdisj, hA5, hB5, hindA, hindB, hdense⟩, hexp12⟩ := hbig
    refine branchA_dense_bipartite_le_173 hno9 halpha12 ?_ hdisj hA5 hB5 hindA hindB hdense
    intro Z hZ11 hZle
    rw [orderedEdgesIn_eq_two_mul_ind]
    have hbd := f0_bound_11_to_21 Z.card {x // x ∈ (Z : Set (Fin 33))} (G.induce (Z : Set (Fin 33)))
      (by simp) hZ11 (by omega) (hno9_Z Z)
    omega
  · -- Case 2: EVERY dense seed has `firstExpCard ≤ 11` ⇒ `hF` holds for ALL `11 ≤ Z.card ≤ 23`!
    push Not at hbig
    obtain ⟨hdisj0, hA50, hB50, hindA0, hindB0, hdense0⟩ := hseed0
    refine branchA_dense_bipartite_le_173 hno9 halpha12 ?_ hdisj0 hA50 hB50 hindA0 hindB0 hdense0
    intro Z hZ11 hZle
    have hZ23 : Z.card ≤ 23 := by
      have hexp10 : 10 ≤ firstExpCard G A0 B0 := by
        unfold firstExpCard
        have h1 : A0.card ≤ (A0 ∪ Finset.univ.filter (fun v => v ∉ A0 ∧ v ∉ B0 ∧ 2 ≤ (B0.filter (G.Adj v)).card)).card :=
          Finset.card_le_card Finset.subset_union_left
        have h2 : B0.card ≤ (B0 ∪ Finset.univ.filter (fun v => v ∉ A0 ∧ v ∉ B0 ∧ 2 ≤ (A0.filter (G.Adj v)).card)).card :=
          Finset.card_le_card Finset.subset_union_left
        omega
      omega
    by_cases hZ21 : Z.card ≤ 21
    · rw [orderedEdgesIn_eq_two_mul_ind]
      have hbd := f0_bound_11_to_21 Z.card {x // x ∈ (Z : Set (Fin 33))} (G.induce (Z : Set (Fin 33)))
        (by simp) hZ11 hZ21 (hno9_Z Z)
      omega
    · have hZ22_23 : Z.card = 22 ∨ Z.card = 23 := by omega
      by_cases hK55 : HasK55 (G.induce (Z : Set (Fin 33)))
      · -- `Z` contains a `K_{5,5}` `(P, Q)` ⇒ `firstExpCard G P Q ≤ 11` ⇒ `orderedEdgesIn G Z ≤ 182 ≤ 2 * Ftable Z.card`!
        obtain ⟨Ps, Qs, hPQ_disj_s, hPs5, hQs5, hPQ_adj_s⟩ := hK55
        let P : Finset (Fin 33) := Ps.image Subtype.val
        let Q : Finset (Fin 33) := Qs.image Subtype.val
        have hP5 : P.card = 5 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hPs5]
        have hQ5 : Q.card = 5 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hQs5]
        have hPQ_disj : Disjoint P Q := by
          rw [Finset.disjoint_left]; intro x hxP hxQ
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxP
          obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hxQ
          exact Finset.disjoint_left.mp hPQ_disj_s ha ((Subtype.ext heq) ▸ hb)
        have hPQ_adj : ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b := by
          intro a ha b hb
          obtain ⟨as, has, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨bs, hbs, rfl⟩ := Finset.mem_image.mp hb
          exact hPQ_adj_s as has bs hbs
        have hPsubZ : P ⊆ Z := fun x hx => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
        have hQsubZ : Q ⊆ Z := fun x hx => by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx; exact b.2
        have hstab := R3C9Thm3.astra_k55_stability hno9 hP5 hQ5 hPQ_disj hPQ_adj
        have hindP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v := fun u hu v hv =>
          hstab.2.1 u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
        have hindQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v := fun u hu v hv =>
          hstab.2.2 u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
        have hcross25 : crossEdges G P Q = 25 := by
          unfold crossEdges
          have heq : (P ×ˢ Q).filter (fun e => G.Adj e.1 e.2) = P ×ˢ Q := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
            exact fun h => hPQ_adj a h.1 b h.2
          rw [heq, Finset.card_product, hP5, hQ5]
        have hseedPQ : DenseSeed G P Q := ⟨hPQ_disj, hP5, hQ5, hindP, hindQ, by omega⟩
        have hexpPQ : firstExpCard G P Q ≤ 11 := by have := hbig P Q hseedPQ; omega
        -- At most `1` vertex outside `P ∪ Q` has `≥ 2` neighbors in `P` or `Q`!
        let Y0 := Finset.univ.filter (fun v => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (Q.filter (G.Adj v)).card)
        let X0 := Finset.univ.filter (fun v => v ∉ P ∧ v ∉ Q ∧ 2 ≤ (P.filter (G.Adj v)).card)
        have hdisj_PY : Disjoint P Y0 := by
          rw [Finset.disjoint_left]; intro v hvP hvY; exact (Finset.mem_filter.mp hvY).2.1 hvP
        have hdisj_QX : Disjoint Q X0 := by
          rw [Finset.disjoint_left]; intro v hvQ hvX; exact (Finset.mem_filter.mp hvX).2.2.1 hvQ
        have hXY_le1 : X0.card + Y0.card ≤ 1 := by
          unfold firstExpCard at hexpPQ
          change (P ∪ Y0).card + (Q ∪ X0).card ≤ 11 at hexpPQ
          rw [Finset.card_union_of_disjoint hdisj_PY, Finset.card_union_of_disjoint hdisj_QX, hP5, hQ5] at hexpPQ
          omega
        -- No external vertex touches both `P` and `Q` (from `expand_core_separation`)
        have hcPQ : CorePaths G P Q 2 := k55_has_core_paths_2 hPQ_disj hP5 hQ5 hindP hindQ hPQ_adj
        have hsep := fun w => expand_core_separation hno9 (by omega : 2 ≤ 6) hcPQ (w := w)
        -- Decompose `Z = (P ∪ Q) ∪ R` with `R = Z \ (P ∪ Q)` (`R.card ∈ {12, 13}`)
        let R := Z \ (P ∪ Q)
        have hPQ_sub_Z : P ∪ Q ⊆ Z := Finset.union_subset hPsubZ hQsubZ
        have hRcard : R.card = Z.card - 10 := by
          rw [Finset.card_sdiff_of_subset hPQ_sub_Z, Finset.card_union_of_disjoint hPQ_disj, hP5, hQ5]
        have hPQ_ord : orderedEdgesIn G (P ∪ Q) ≤ 50 := by
          rw [orderedEdgesIn_union_disj' G hPQ_disj]
          have hP0 : orderedEdgesIn G P = 0 := by
            unfold orderedEdgesIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp; exact hindP p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
          have hQ0 : orderedEdgesIn G Q = 0 := by
            unfold orderedEdgesIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp; exact hindQ p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
          have hcr_sym : crossEdges G Q P ≤ 25 := by
            unfold crossEdges
            calc ((Q ×ˢ P).filter (fun e => G.Adj e.1 e.2)).card ≤ (Q ×ˢ P).card := Finset.card_filter_le _ _
              _ = Q.card * P.card := Finset.card_product Q P
              _ = 25 := by rw [hP5, hQ5]
          omega
        have hcross_R : crossEdges G R (P ∪ Q) ≤ 5 + R.card := by
          rw [crossEdges_eq_sum]
          let Shi := R.filter (fun v => 2 ≤ ((P ∪ Q).filter (G.Adj v)).card)
          have hShi_sub : Shi ⊆ X0 ∪ Y0 := by
            intro v hv
            obtain ⟨hvR, hv2⟩ := Finset.mem_filter.mp hv
            have hvnot : v ∉ P ∪ Q := (Finset.mem_sdiff.mp hvR).2
            have hvP : v ∉ P := fun h => hvnot (Finset.mem_union_left _ h)
            have hvQ : v ∉ Q := fun h => hvnot (Finset.mem_union_right _ h)
            have hpart : ((P ∪ Q).filter (G.Adj v)).card = (P.filter (G.Adj v)).card + (Q.filter (G.Adj v)).card := by
              rw [Finset.filter_union, Finset.card_union_of_disjoint]
              exact Finset.disjoint_left.mpr fun x h1 h2 =>
                Finset.disjoint_left.mp hPQ_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
            by_cases hPpos : 0 < (P.filter (G.Adj v)).card
            · obtain ⟨a, ha⟩ := Finset.card_pos.mp hPpos
              have hQ0 : (Q.filter (G.Adj v)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro b hb hvb
                exact hsep v hvP hvQ (Finset.mem_filter.mp ha).1 hb ⟨(Finset.mem_filter.mp ha).2, hvb⟩
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, hvQ, by omega⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, hvQ, by omega⟩)
          have hShi_le1 : Shi.card ≤ 1 := by
            have := Finset.card_le_card hShi_sub
            have := Finset.card_union_le X0 Y0
            omega
          have hdeg_le : ∀ v ∈ R, ((P ∪ Q).filter (G.Adj v)).card ≤ if v ∈ Shi then 5 else 1 := by
            intro v hv
            split_ifs with hhi
            · have hvnot : v ∉ P ∪ Q := (Finset.mem_sdiff.mp hv).2
              have hvP : v ∉ P := fun h => hvnot (Finset.mem_union_left _ h)
              have hvQ : v ∉ Q := fun h => hvnot (Finset.mem_union_right _ h)
              have hpart : ((P ∪ Q).filter (G.Adj v)).card = (P.filter (G.Adj v)).card + (Q.filter (G.Adj v)).card := by
                rw [Finset.filter_union, Finset.card_union_of_disjoint]
                exact Finset.disjoint_left.mpr fun x h1 h2 =>
                  Finset.disjoint_left.mp hPQ_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
              have h1 : (P.filter (G.Adj v)).card ≤ 5 := (Finset.card_filter_le _ _).trans (by omega)
              have h2 : (Q.filter (G.Adj v)).card ≤ 5 := (Finset.card_filter_le _ _).trans (by omega)
              by_cases hPpos : 0 < (P.filter (G.Adj v)).card
              · obtain ⟨a, ha⟩ := Finset.card_pos.mp hPpos
                have hQ0 : (Q.filter (G.Adj v)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro b hb hvb
                  exact hsep v hvP hvQ (Finset.mem_filter.mp ha).1 hb ⟨(Finset.mem_filter.mp ha).2, hvb⟩
                omega
              · omega
            · by_contra hgt; push Not at hgt
              exact hhi (Finset.mem_filter.mpr ⟨hv, by omega⟩)
          calc ∑ v ∈ R, ((P ∪ Q).filter (G.Adj v)).card
              ≤ ∑ v ∈ R, (if v ∈ Shi then 5 else 1) := Finset.sum_le_sum hdeg_le
            _ = ∑ v ∈ R, (1 + if v ∈ Shi then 4 else 0) := by
                refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
            _ = R.card + 4 * Shi.card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
                have heq : R.filter (· ∈ Shi) = Shi := by
                  ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro hv; exact (Finset.mem_filter.mp hv).1
                rw [heq]
            _ ≤ 5 + R.card := by omega
        have hR_ord : orderedEdgesIn G R ≤ 96 := by
          rw [orderedEdgesIn_eq_two_mul_ind]
          have hbd := f0_bound_11_to_21 R.card {x // x ∈ (R : Set (Fin 33))} (G.induce (R : Set (Fin 33)))
            (by simp) (by omega) (by omega) (hno9_Z R)
          have hF : Ftable R.card ≤ 48 := by
            have : R.card = 12 ∨ R.card = 13 := by omega
            rcases this with h12 | h13
            · rw [h12]; decide
            · rw [h13]; decide
          omega
        have hunion : (P ∪ Q) ∪ R = Z := Finset.union_sdiff_of_subset hPQ_sub_Z
        have hdec := orderedEdgesIn_union_disj' G (S := P ∪ Q) (T := R) Finset.disjoint_sdiff
        rw [hunion] at hdec
        rcases hZ22_23 with h22 | h23
        · have hF22 : Ftable 22 = 116 := by decide
          rw [h22, hF22]; omega
        · have hF23 : Ftable 23 = 124 := by decide
          rw [h23, hF23]; omega
      · -- `Z` is `K_{5,5}`-free ⇒ `f0_bound_22_23_k55_free` applies!
        rw [orderedEdgesIn_eq_two_mul_ind]
        have hcardZ : Fintype.card {x // x ∈ (Z : Set (Fin 33))} = Z.card := by simp
        have hbd := f0_bound_22_23_k55_free (G.induce (Z : Set (Fin 33))) (hno9_Z Z) hK55 (hcardZ ▸ hZ22_23)
        rw [hcardZ] at hbd
        omega

/-- **Corollary (`piece3_k55_le_173_uncond`):**
    Every `C_9`-free graph `G` on `Fin 33` with `α(G) ≤ 12` containing a `K_{5,5}` subgraph
    satisfies **`G.edgeFinset.card ≤ 173`**! -/
theorem piece3_k55_le_173_uncond {G : SimpleGraph (Fin 33)} [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    (hK55 : HasK55 G) :
    G.edgeFinset.card ≤ 173 := by
  obtain ⟨A, B, hdisj, hA5, hB5, hcomp⟩ := hK55
  have hstab := R3C9Thm3.astra_k55_stability hno9 hA5 hB5 hdisj hcomp
  have hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv =>
    hstab.2.1 u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
  have hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv =>
    hstab.2.2 u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
  have hcross25 : crossEdges G A B = 25 := by
    unfold crossEdges
    have heq : (A ×ˢ B).filter (fun e => G.Adj e.1 e.2) = A ×ˢ B := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
      exact fun h => hcomp a h.1 b h.2
    rw [heq, Finset.card_product, hA5, hB5]
  exact piece3_dense_bipartite_le_173_uncond hno9 halpha12 ⟨hdisj, hA5, hB5, hindA, hindB, by omega⟩


end R3C9Piece3
