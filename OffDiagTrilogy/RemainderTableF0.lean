module

public import OffDiagTrilogy.ErdosGallaiC9
public import OffDiagTrilogy.AstraThm2
public import OffDiagTrilogy.AstraThm3
public import OffDiagTrilogy.AstraBranchA173

@[expose] public section

/-!
# Remainder Table `F_0(11..23)` & 100% Unconditional Piece 3 (`e(R) ≤ 173`)

Bounds on the remainder:
1. `shortest_cycle_internal_le_sq_div_4`: on a shortest cycle `C` of length `ℓ ≥ 10` in a `C_9`-free
   graph, `2 * orderedEdgesIn H C ≤ ℓ * ℓ` (i.e. `e(H[C]) ≤ ⌊ℓ²/4⌋`, in particular `≤ 25` for `ℓ = 10`).
2. `f0_bound_11_to_15`: for `11 ≤ n ≤ 15`, every `C_9`-free graph has `e(H) ≤ Ftable n`.
3. `f0_bound_16`: for `n = 16`, every `C_9`-free graph has `e(H) ≤ 65`.
4. `exists_low_deg_of_c9_free_ge_17` & `f0_bound_17_to_21`: for `17 ≤ n ≤ 21`, every `C_9`-free
   graph has `e(H) ≤ Ftable n` (`74, 83, 93, 103, 114`).
5. `f0_bound_22_23_k55_free` & `piece3_dense_bipartite_le_173_uncond`: 100% unconditional Piece 3!

Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).
-/

namespace R3C9RemainderF0

open SimpleGraph R3C9ErdosGallai R3C9BranchA

/-! ### Helper: Bridge between `R3C9BranchA.orderedEdgesIn` and `SimpleGraph.edgeFinset.card` -/

lemma two_mul_edgeFinset_eq_ordered {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card = orderedEdgesIn H Finset.univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : W, H.degree v = crossEdges H Finset.univ Finset.univ
  have hce : crossEdges H Finset.univ Finset.univ = ∑ u : W, (Finset.univ.filter (H.Adj u)).card := by
    unfold crossEdges
    have hbi : (Finset.univ ×ˢ Finset.univ : Finset (W × W)).filter (fun p => H.Adj p.1 p.2) =
        Finset.univ.biUnion (fun u => (Finset.univ.filter (H.Adj u)).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨u', v', h, heq⟩
        have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
        subst h1; subst h2; exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  rw [hce]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← H.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

lemma orderedEdgesIn_eq_two_mul_induce {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    orderedEdgesIn H S = 2 * (H.induce (S : Set W)).edgeFinset.card := by
  rw [two_mul_edgeFinset_eq_ordered]
  unfold orderedEdgesIn
  refine Finset.card_bij (fun p hp =>
    (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
     ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h)
  · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, (Finset.mem_filter.mp hp).2⟩, rfl⟩

lemma orderedEdgesIn_le_clique {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    orderedEdgesIn H S ≤ S.card * (S.card - 1) := by
  unfold orderedEdgesIn
  have hsub : (S ×ˢ S).filter (fun p => H.Adj p.1 p.2) ⊆ S.offDiag := by
    intro ⟨u, v⟩ hp
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have h2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_offDiag.mpr ⟨h1.1, h1.2, H.ne_of_adj h2⟩
  calc ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card
      ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S
    _ = S.card * (S.card - 1) := by
      cases hc : S.card with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]

lemma orderedEdgesIn_union_disj {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {S T : Finset W} (hdisj : Disjoint S T) :
    orderedEdgesIn H (S ∪ T) = orderedEdgesIn H S + 2 * crossEdges H S T + orderedEdgesIn H T := by
  unfold orderedEdgesIn crossEdges
  have h1 : (S ∪ T) ×ˢ (S ∪ T) = (S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S) ∪ (T ×ˢ T) := by
    ext ⟨u, v⟩; simp only [Finset.mem_product, Finset.mem_union]; tauto
  have hf : ∀ A B : Finset (W × W), Disjoint A B →
      ((A ∪ B).filter (fun p => H.Adj p.1 p.2)).card =
      (A.filter (fun p => H.Adj p.1 p.2)).card + (B.filter (fun p => H.Adj p.1 p.2)).card := by
    intro A B hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB)]
  have hd1 : Disjoint (S ×ˢ S) (S ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ ha hb
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp ha).2 (Finset.mem_product.mp hb).2
  have hd2 : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T)) (T ×ˢ S) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ ha hb
    have huT := (Finset.mem_product.mp hb).1
    rcases Finset.mem_union.mp ha with h1a | h1b
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1a).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1b).1 huT
  have hd3 : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S)) (T ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ ha hb
    have huT := (Finset.mem_product.mp hb).1
    have hvT := (Finset.mem_product.mp hb).2
    rcases Finset.mem_union.mp ha with h1a | h1c
    · rcases Finset.mem_union.mp h1a with h1aa | h1ab
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1aa).1 huT
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1ab).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1c).2 hvT
  rw [h1, hf _ _ hd3, hf _ _ hd2, hf _ _ hd1]
  have hsym : ((T ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card =
      ((S ×ˢ T).filter (fun p => H.Adj p.1 p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩
  omega

lemma crossEdges_eq_sum_deg' {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S T : Finset W) :
    crossEdges H S T = ∑ u ∈ S, (T.filter (H.Adj u)).card := by
  unfold crossEdges
  have hbi : (S ×ˢ T).filter (fun p => H.Adj p.1 p.2) =
      S.biUnion (fun u => (T.filter (H.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
      have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

/-! ### Lemma 6.1: Shortest Long Cycle Internal Bound `e(H[C]) ≤ ⌊ℓ²/4⌋` -/

/-- **Lemma 6.1 (`shortest_cycle_internal_le_sq_div_4`):**
    If `C` is a shortest cycle of length `ℓ ≥ 10` in a `C_9`-free graph `H` (i.e. `¬ cycleGraph (ℓ - 1) ⊑ H`),
    then **`2 * orderedEdgesIn H C ≤ ℓ * ℓ`** (equivalently `4 * e(H[C]) ≤ ℓ²`)! -/
theorem shortest_cycle_internal_le_sq_div_4 {W : Type} [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {ℓ : ℕ} (hℓ10 : 10 ≤ ℓ) (hno_prev : ¬ (cycleGraph (ℓ - 1) ⊑ H))
    (φ : (cycleGraph ℓ).Copy H) :
    2 * orderedEdgesIn H (Finset.univ.image (fun i : Fin ℓ => φ i)) ≤ ℓ * ℓ := by
  let C : Finset W := Finset.univ.image (fun i : Fin ℓ => φ i)
  have hdeg_sum : ∀ a : Fin ℓ,
      (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ a) (φ k))).card +
      (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ (R3C9Thm2.shiftFin (by omega) a (ℓ - 1))) (φ k))).card ≤ ℓ := by
    intro a
    have hno_pair : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ - 1 →
        ¬ (H.Adj (φ a) (φ (R3C9Thm2.shiftFin (by omega) a k)) ∧
           H.Adj (φ (R3C9Thm2.shiftFin (by omega) a (ℓ - 1))) (φ (R3C9Thm2.shiftFin (by omega) a (k - 2)))) := by
      intro k hk2 hkl
      rintro ⟨h1, h2⟩
      apply hno_prev
      let m := ℓ - 1
      let idx : ℕ → ℕ := fun jv =>
        if jv = 0 then 0
        else if jv ≤ ℓ - k then k + jv - 1
        else k - 2 - (jv - (ℓ - k + 1))
      have hidx_lt : ∀ j : Fin m, idx j.val < ℓ := by
        intro j; dsimp only [idx]; split_ifs <;> omega
      have hidx_inj : ∀ x y : Fin m, idx x.val = idx y.val → x = y := by
        intro x y hxy
        dsimp only [idx] at hxy
        apply Fin.ext
        split_ifs at hxy <;> omega
      let f : Fin m → W := fun j => φ (R3C9Thm2.shiftFin (by omega) a (idx j.val))
      apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ m) f
      · intro x y hxy
        exact hidx_inj x y (R3C9Thm2.shiftFin_inj (by omega) a (hidx_lt x) (hidx_lt y) (φ.injective hxy))
      · intro j
        have hstep_mod : ((j.val + 1) % m) = if j.val + 1 = m then 0 else j.val + 1 := by
          split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        by_cases hj0 : j.val = 0
        · have hnext : (j.val + 1) % m = 1 := by rw [hstep_mod, if_neg (by omega)]; omega
          have hfx : idx j.val = 0 := by simp [idx, hj0]
          have hfy : idx ((j.val + 1) % m) = k := by
            rw [hnext]; dsimp only [idx]; rw [if_neg (by omega), if_pos (by omega)]; omega
          dsimp only [f]; rw [hfx, hfy, R3C9Thm2.shiftFin_zero]; exact h1
        · by_cases hj_mid : j.val = ℓ - k
          · have hfx : idx j.val = ℓ - 1 := by dsimp only [idx]; split_ifs <;> omega
            by_cases hk2_eq : k = 2
            · have hnext : (j.val + 1) % m = 0 := by rw [hstep_mod, if_pos (by omega)]
              have hfy : idx ((j.val + 1) % m) = 0 := by rw [hnext]; rfl
              dsimp only [f]; rw [hfx, hfy]; simpa [hk2_eq] using h2
            · have hnext : (j.val + 1) % m = ℓ - k + 1 := by rw [hstep_mod, if_neg (by omega)]; omega
              have hfy : idx ((j.val + 1) % m) = k - 2 := by
                rw [hnext]; dsimp only [idx]; rw [if_neg (by omega), if_neg (by omega)]; omega
              dsimp only [f]; rw [hfx, hfy]; exact h2
          · by_cases hj_end : j.val + 1 = m
            · have hnext : (j.val + 1) % m = 0 := by rw [hstep_mod, if_pos hj_end]
              have hfx : idx j.val = 1 := by dsimp only [idx]; split_ifs <;> omega
              have hfy : idx ((j.val + 1) % m) = 0 := by rw [hnext]; rfl
              dsimp only [f]; rw [hfx, hfy]
              simpa [R3C9Thm2.shiftFin_zero] using (R3C9Thm2.copy_step_shift (by omega) φ a 0).symm
            · have hnext : (j.val + 1) % m = j.val + 1 := by rw [hstep_mod, if_neg hj_end]
              by_cases hj_lo : j.val < ℓ - k
              · have hfx : idx j.val = k + j.val - 1 := by dsimp only [idx]; split_ifs <;> omega
                have hfy : idx ((j.val + 1) % m) = (k + j.val - 1) + 1 := by
                  rw [hnext]; dsimp only [idx]; rw [if_neg (by omega), if_pos (by omega)]; omega
                dsimp only [f]; rw [hfx, hfy]; exact R3C9Thm2.copy_step_shift (by omega) φ a (k + j.val - 1)
              · have hfx : idx j.val = (k - 2 - (j.val + 1 - (ℓ - k + 1))) + 1 := by
                  dsimp only [idx]; rw [if_neg hj0, if_neg (by omega)]; omega
                have hfy : idx ((j.val + 1) % m) = k - 2 - (j.val + 1 - (ℓ - k + 1)) := by
                  rw [hnext]; dsimp only [idx]; rw [if_neg (by omega), if_neg (by omega)]
                dsimp only [f]; rw [hfx, hfy]
                exact (R3C9Thm2.copy_step_shift (by omega) φ a (k - 2 - (j.val + 1 - (ℓ - k + 1)))).symm
    let A : Finset ℕ := (Finset.range ℓ).filter (fun k => H.Adj (φ a) (φ (R3C9Thm2.shiftFin (by omega) a k)))
    let B : Finset ℕ := (Finset.range ℓ).filter (fun k => H.Adj (φ (R3C9Thm2.shiftFin (by omega) a (ℓ - 1))) (φ (R3C9Thm2.shiftFin (by omega) a k)))
    have hinv : ∀ k : ℕ, k < ℓ → (((a.val + k) % ℓ) + ℓ - a.val) % ℓ = k := by
      intro k hk
      by_cases h1 : a.val + k < ℓ
      · rw [Nat.mod_eq_of_lt h1]
        have : a.val + k + ℓ - a.val = k + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have h2 : (a.val + k) % ℓ = a.val + k - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2]
        have : a.val + k - ℓ + ℓ - a.val = k := by omega
        rw [this, Nat.mod_eq_of_lt hk]
    have hA_eq : (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ a) (φ k))).card = A.card := by
      refine Finset.card_bij (fun k _ => (k.val + ℓ - a.val) % ℓ) ?_ ?_ ?_
      · intro k hk
        have hadj := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        have hsh : R3C9Thm2.shiftFin (by omega) a ((k.val + ℓ - a.val) % ℓ) = k := by
          apply Fin.ext; dsimp [R3C9Thm2.shiftFin]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (k.val + ℓ - a.val) = k.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        rw [hsh]; exact hadj
      · intro k1 _ k2 _ heq
        have h1 : R3C9Thm2.shiftFin (by omega) a ((k1.val + ℓ - a.val) % ℓ) = k1 := by
          apply Fin.ext; dsimp [R3C9Thm2.shiftFin]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (k1.val + ℓ - a.val) = k1.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
        have h2 : R3C9Thm2.shiftFin (by omega) a ((k2.val + ℓ - a.val) % ℓ) = k2 := by
          apply Fin.ext; dsimp [R3C9Thm2.shiftFin]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (k2.val + ℓ - a.val) = k2.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k2.isLt]
        rw [← h1, ← h2, heq]
      · intro k hk
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hadj := (Finset.mem_filter.mp hk).2
        exact ⟨R3C9Thm2.shiftFin (by omega) a k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hinv k hlt⟩
    have hB_eq : (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ (R3C9Thm2.shiftFin (by omega) a (ℓ - 1))) (φ k))).card = B.card := by
      refine Finset.card_bij (fun k _ => (k.val + ℓ - a.val) % ℓ) ?_ ?_ ?_
      · intro k hk
        have hadj := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        have hsh : R3C9Thm2.shiftFin (by omega) a ((k.val + ℓ - a.val) % ℓ) = k := by
          apply Fin.ext; dsimp [R3C9Thm2.shiftFin]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (k.val + ℓ - a.val) = k.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        rw [hsh]; exact hadj
      · intro k1 _ k2 _ heq
        have h1 : R3C9Thm2.shiftFin (by omega) a ((k1.val + ℓ - a.val) % ℓ) = k1 := by
          apply Fin.ext; dsimp [R3C9Thm2.shiftFin]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (k1.val + ℓ - a.val) = k1.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
        have h2 : R3C9Thm2.shiftFin (by omega) a ((k2.val + ℓ - a.val) % ℓ) = k2 := by
          apply Fin.ext; dsimp [R3C9Thm2.shiftFin]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (k2.val + ℓ - a.val) = k2.val + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k2.isLt]
        rw [← h1, ← h2, heq]
      · intro k hk
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hadj := (Finset.mem_filter.mp hk).2
        exact ⟨R3C9Thm2.shiftFin (by omega) a k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hinv k hlt⟩
    rw [hA_eq, hB_eq]
    let A' := A.filter (fun k => 2 ≤ k)
    let B' := (B.filter (fun k => k ≤ ℓ - 3)).image (· + 2)
    have hA_le : A.card ≤ A'.card + 1 := by
      have hsub : A ⊆ insert 1 A' := by
        intro k hk
        by_cases hk0 : k = 0
        · exfalso; have hadj := (Finset.mem_filter.mp hk).2
          rw [hk0, R3C9Thm2.shiftFin_zero] at hadj; exact H.loopless.irrefl _ hadj
        · by_cases hk1 : k = 1
          · rw [hk1]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, by omega⟩)
      calc A.card ≤ (insert 1 A').card := Finset.card_le_card hsub
        _ ≤ A'.card + 1 := Finset.card_insert_le _ _
    have hB_le : B.card ≤ B'.card + 1 := by
      have hB'_eq : B'.card = (B.filter (fun k => k ≤ ℓ - 3)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by omega)
      rw [hB'_eq]
      have hsub : B ⊆ insert (ℓ - 2) (B.filter (fun k => k ≤ ℓ - 3)) := by
        intro k hk
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        by_cases hkl : k = ℓ - 1
        · exfalso; have hadj := (Finset.mem_filter.mp hk).2
          rw [hkl] at hadj; exact H.loopless.irrefl _ hadj
        · by_cases hk2 : k = ℓ - 2
          · rw [hk2]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, by omega⟩)
      calc B.card ≤ (insert (ℓ - 2) (B.filter (fun k => k ≤ ℓ - 3))).card := Finset.card_le_card hsub
        _ ≤ (B.filter (fun k => k ≤ ℓ - 3)).card + 1 := Finset.card_insert_le _ _
    have hdisj : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro k hkA hkB
      obtain ⟨hkA1, hk2⟩ := Finset.mem_filter.mp hkA
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hkA1).1
      obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hkB
      have hjB1 := (Finset.mem_filter.mp hjB).1
      have hj3 := (Finset.mem_filter.mp hjB).2
      exact hno_pair (j + 2) (by omega) (by omega)
        ⟨(Finset.mem_filter.mp hkA1).2, by simpa using (Finset.mem_filter.mp hjB1).2⟩
    have hsub_icc : A' ∪ B' ⊆ Finset.Icc 2 (ℓ - 1) := by
      intro k hk
      rcases Finset.mem_union.mp hk with hkA | hkB
      · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hkA).1).1
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hkA).2, by omega⟩
      · obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hkB
        exact Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_filter.mp hjB).2; omega⟩
    have hsum_AB' : A'.card + B'.card ≤ ℓ - 2 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hle := Finset.card_le_card hsub_icc
      simp only [Nat.card_Icc] at hle; omega
    omega
  have hord_eq : orderedEdgesIn H C = ∑ a : Fin ℓ, (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ a) (φ k))).card := by
    rw [show orderedEdgesIn H C = crossEdges H C C from rfl, crossEdges_eq_sum_deg']
    dsimp only [C]
    rw [Finset.sum_image (g := fun i : Fin ℓ => φ i) (fun x _ y _ h => φ.injective h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.card_bij (fun w _ => (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1).choose) ?_ ?_ ?_
    · intro w hw
      have hw1 := (Finset.mem_filter.mp hw).1
      have hw2 := (Finset.mem_filter.mp hw).2
      have hspec := (Finset.mem_image.mp hw1).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec.2]; exact hw2⟩
    · intro w1 hw1 w2 hw2 heq
      have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hw1).1).choose_spec.2
      have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hw2).1).choose_spec.2
      rw [← h1, ← h2, heq]
    · intro k hk
      have hadj := (Finset.mem_filter.mp hk).2
      refine ⟨φ k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hadj⟩, ?_⟩
      apply φ.injective
      exact (Finset.mem_image.mp (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hadj⟩ |> Finset.mem_filter.mp).1).choose_spec.2
  have hshift_sum : ∑ a : Fin ℓ, (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ (R3C9Thm2.shiftFin (by omega) a (ℓ - 1))) (φ k))).card =
      ∑ a : Fin ℓ, (Finset.univ.filter (fun k : Fin ℓ => H.Adj (φ a) (φ k))).card := by
    refine Fintype.sum_equiv
      ⟨fun a => R3C9Thm2.shiftFin (by omega) a (ℓ - 1), fun a => R3C9Thm2.shiftFin (by omega) a 1,
       fun a => by dsimp; rw [R3C9Thm2.shiftFin_add]; apply Fin.ext; simp [R3C9Thm2.shiftFin, Nat.sub_add_cancel (by omega : 1 ≤ ℓ), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt],
       fun a => by dsimp; rw [R3C9Thm2.shiftFin_add]; apply Fin.ext; simp [R3C9Thm2.shiftFin, show 1 + (ℓ - 1) = ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]⟩ _ _ (fun _ => rfl)
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ))) (fun a _ => hdeg_sum a)
  rw [Finset.sum_add_distrib, hshift_sum, ← two_mul, ← hord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  exact htot

/-! ### Lemma 6.2a: `e(H) ≤ Ftable n` for `11 ≤ n ≤ 15` and `n = 16` -/

/-- Helper: lift `cycleGraph k ⊑ H` from `∃ k ≥ 9, cycleGraph k ⊑ H` to a shortest long cycle `ℓ ≥ 10`. -/
private lemma exists_shortest_long_cycle_c9 {W : Type} [Fintype W] {H : SimpleGraph W}
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (hex : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ H) :
    ∃ ℓ : ℕ, 10 ≤ ℓ ∧ ℓ ≤ Fintype.card W ∧
      (∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ H)) ∧
      cycleGraph ℓ ⊑ H := by
  classical
  let ℓ := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 9 ≤ k → k < ℓ → ¬ (cycleGraph k ⊑ H) := fun k hk9 hklt hcy =>
    Nat.find_min hex hklt ⟨hk9, hcy⟩
  have h10 : 10 ≤ ℓ := by
    by_contra hlt
    have : ℓ = 9 := by omega
    exact hno9 (this ▸ hspec.2)
  rcases hspec.2 with ⟨φ⟩
  have hle : ℓ ≤ Fintype.card W := by
    have := Fintype.card_le_of_injective φ φ.injective
    rwa [Fintype.card_fin] at this
  exact ⟨ℓ, h10, hle, hmin, ⟨φ⟩⟩

/-- Helper: cross-edges from `R = univ \ C` to `C = image φ` equals sum of `Fin ℓ` degrees. -/
private lemma crossEdges_to_cycle_image {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {ℓ : ℕ} (φ : (cycleGraph ℓ).Copy H)
    (R : Finset W) :
    crossEdges H R (Finset.univ.image (fun i : Fin ℓ => φ i)) =
      ∑ u ∈ R, (Finset.univ.filter (fun i : Fin ℓ => H.Adj u (φ i))).card := by
  rw [crossEdges_eq_sum_deg']
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.card_bij (fun w _ => (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1).choose) ?_ ?_ ?_
  · intro w hw
    have hw1 := (Finset.mem_filter.mp hw).1
    have hw2 := (Finset.mem_filter.mp hw).2
    have hspec := (Finset.mem_image.mp hw1).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec.2]; exact hw2⟩
  · intro w1 hw1 w2 hw2 heq
    have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hw1).1).choose_spec.2
    have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hw2).1).choose_spec.2
    rw [← h1, ← h2, heq]
  · intro i hi
    have hadj := (Finset.mem_filter.mp hi).2
    refine ⟨φ i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hadj⟩, ?_⟩
    apply φ.injective
    exact (Finset.mem_image.mp (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hadj⟩ |> Finset.mem_filter.mp).1).choose_spec.2

private lemma crossEdges_symm' {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S T : Finset W) :
    crossEdges H S T = crossEdges H T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

/-- **Lemma 6.2a (`f0_bound_11_to_15`):** For `11 ≤ n ≤ 15`, every `C_9`-free graph on `n` vertices
    has `H.edgeFinset.card ≤ Ftable n` (`40, 44, 48, 52, 60`). -/
theorem f0_bound_11_to_15 {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (hlo : 11 ≤ Fintype.card W) (hhi : Fintype.card W ≤ 15) :
    H.edgeFinset.card ≤ Ftable (Fintype.card W) := by
  set n := Fintype.card W with hn_def
  by_cases hex : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ H
  · obtain ⟨ℓ, hℓ10, hℓn, hmin, ⟨φ⟩⟩ := exists_shortest_long_cycle_c9 hno9 hex
    let C : Finset W := Finset.univ.image (fun i : Fin ℓ => φ i)
    let R : Finset W := Finset.univ \ C
    have hCcard : C.card = ℓ := by
      dsimp only [C]
      rw [Finset.card_image_of_injective (f := fun i : Fin ℓ => φ i) _ (fun a b h => φ.injective h),
          Finset.card_univ, Fintype.card_fin]
    have hRcard : C.card + R.card = n := by
      have := Finset.card_union_of_disjoint (s := C) (t := R) Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ] at this
      omega
    have hord : 2 * H.edgeFinset.card = orderedEdgesIn H C + 2 * crossEdges H R C + orderedEdgesIn H R := by
      rw [two_mul_edgeFinset_eq_ordered]
      have hunion : C ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
      rw [← hunion, orderedEdgesIn_union_disj H Finset.disjoint_sdiff, crossEdges_symm' H C R]
    have hno_prev : ¬ (cycleGraph (ℓ - 1) ⊑ H) := by
      by_cases h10 : ℓ = 10
      · subst h10; exact hno9
      · exact hmin (ℓ - 1) (by omega) (by omega)
    have hC_sq : 2 * orderedEdgesIn H C ≤ ℓ * ℓ := shortest_cycle_internal_le_sq_div_4 hℓ10 hno_prev φ
    have hR_cl := orderedEdgesIn_le_clique H R
    by_cases h10 : ℓ = 10
    · subst h10
      have hcross : crossEdges H R C ≤ 5 * R.card := by
        rw [crossEdges_to_cycle_image]
        calc ∑ u ∈ R, (Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i))).card
            ≤ ∑ _u ∈ R, 5 := Finset.sum_le_sum fun u hu => by
              have huC : ∀ j : Fin 10, φ j ≠ u := fun j heq =>
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
              exact (R3C9Thm3.c10_ext_deg_le_five hno9 φ huC).1
          _ = 5 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have htab : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
      rcases htab with h | h | h | h | h
      · have hR1 : R.card = 1 := by omega
        rw [hR1] at hR_cl hcross; rw [h]; change H.edgeFinset.card ≤ 40; omega
      · have hR2 : R.card = 2 := by omega
        rw [hR2] at hR_cl hcross; rw [h]; change H.edgeFinset.card ≤ 44; omega
      · have hR3 : R.card = 3 := by omega
        rw [hR3] at hR_cl hcross; rw [h]; change H.edgeFinset.card ≤ 48; omega
      · have hR4 : R.card = 4 := by omega
        rw [hR4] at hR_cl hcross; rw [h]; change H.edgeFinset.card ≤ 52; omega
      · have hR5 : R.card = 5 := by omega
        rw [hR5] at hR_cl hcross; rw [h]; change H.edgeFinset.card ≤ 60; omega
    · -- `ℓ ≥ 11`
      have h11 : 11 ≤ ℓ := by omega
      have hcross : crossEdges H R C ≤ 3 * R.card := by
        rw [crossEdges_to_cycle_image]
        calc ∑ u ∈ R, (Finset.univ.filter (fun i : Fin ℓ => H.Adj u (φ i))).card
            ≤ ∑ _u ∈ R, 3 := Finset.sum_le_sum fun u hu => by
              have huC : ∀ j : Fin ℓ, φ j ≠ u := fun j heq =>
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
              exact (R3C9Thm2.ext_deg_le_three_on_shortest_long_cycle h11 hmin φ huC).1
          _ = 3 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hR_eq : R.card = n - ℓ := by omega
      rw [hR_eq] at hR_cl hcross
      have hnum : ∀ (a b : ℕ), 11 ≤ a → a ≤ 15 → 11 ≤ b → b ≤ a →
          (b * b) / 2 + 6 * (a - b) + (a - b) * (a - b - 1) ≤ 2 * Ftable a := by
        have ht : ((List.range 16).all fun a => (List.range 16).all fun b =>
            decide (11 ≤ a → 11 ≤ b → b ≤ a →
              (b * b) / 2 + 6 * (a - b) + (a - b) * (a - b - 1) ≤ 2 * Ftable a)) = true := by decide
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
        intro a b ha1 ha2 hb1 hba; exact ht a (by omega) b (by omega) ha1 hb1 hba
      have hbd := hnum n ℓ hlo hhi h11 (by omega)
      omega
  · have hEG := erdos_gallai_c9 W H (fun k hk hcy => hex ⟨k, hk, hcy⟩)
    rw [← hn_def] at hEG
    have htab : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    rcases htab with h | h | h | h | h <;> rw [h] at hEG ⊢ <;> simp only [Ftable] <;> omega

/-- **Lemma 6.2b (`f0_bound_16`):** Every `C_9`-free graph on `16` vertices has `H.edgeFinset.card ≤ 65`. -/
theorem f0_bound_16 {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (h16 : Fintype.card W = 16) :
    H.edgeFinset.card ≤ 65 := by
  by_cases hex : ∃ k : ℕ, 9 ≤ k ∧ cycleGraph k ⊑ H
  · obtain ⟨ℓ, hℓ10, hℓn, hmin, ⟨φ⟩⟩ := exists_shortest_long_cycle_c9 hno9 hex
    let C : Finset W := Finset.univ.image (fun i : Fin ℓ => φ i)
    let R : Finset W := Finset.univ \ C
    have hCcard : C.card = ℓ := by
      dsimp only [C]
      rw [Finset.card_image_of_injective (f := fun i : Fin ℓ => φ i) _ (fun a b h => φ.injective h),
          Finset.card_univ, Fintype.card_fin]
    have hRcard : C.card + R.card = 16 := by
      have := Finset.card_union_of_disjoint (s := C) (t := R) Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, h16] at this
      omega
    have hord : 2 * H.edgeFinset.card = orderedEdgesIn H C + 2 * crossEdges H R C + orderedEdgesIn H R := by
      rw [two_mul_edgeFinset_eq_ordered]
      have hunion : C ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
      rw [← hunion, orderedEdgesIn_union_disj H Finset.disjoint_sdiff, crossEdges_symm' H C R]
    have hno_prev : ¬ (cycleGraph (ℓ - 1) ⊑ H) := by
      by_cases h10 : ℓ = 10
      · subst h10; exact hno9
      · exact hmin (ℓ - 1) (by omega) (by omega)
    have hC_sq : 2 * orderedEdgesIn H C ≤ ℓ * ℓ := shortest_cycle_internal_le_sq_div_4 hℓ10 hno_prev φ
    by_cases h10 : ℓ = 10
    · subst h10
      -- `C.card = 10`, `R.card = 6`, `orderedEdgesIn H C ≤ 50`.
      -- Partition `R` by 5-attachment vertices: `P0` (hits `evenFin10`), `P1` (hits `oddFin10`)!
      let degC (u : W) : ℕ := (Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i))).card
      let P0 := R.filter (fun u => Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i)) = R3C9Thm3.evenFin10)
      let P1 := R.filter (fun u => Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i)) = R3C9Thm3.oddFin10)
      have hdisjP : Disjoint P0 P1 := by
        rw [Finset.disjoint_left]; intro u h0 h1
        have heq := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
        have hmem : (0 : Fin 10) ∈ R3C9Thm3.evenFin10 := by decide
        rw [heq] at hmem; exact absurd hmem (by decide)
      -- Every `u ∈ R` has `degC u ≤ 4 + (if u ∈ P0 ∪ P1 then 1 else 0)`!
      have hdeg_le : ∀ u ∈ R, degC u ≤ 4 + (if u ∈ P0 ∪ P1 then 1 else 0) := by
        intro u hu
        have huC : ∀ j : Fin 10, φ j ≠ u := fun j heq =>
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        have h5 := R3C9Thm3.c10_ext_deg_le_five hno9 φ huC
        by_cases heq5 : degC u = 5
        · rcases h5.2 heq5 with hev | hodd
          · have hm : u ∈ P0 ∪ P1 := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hev⟩)
            simp only [hm, ↓reduceIte]; omega
          · have hm : u ∈ P0 ∪ P1 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hodd⟩)
            simp only [hm, ↓reduceIte]; omega
        · have : degC u ≤ 5 := h5.1; omega
      have hcross_le : crossEdges H R C ≤ 24 + P0.card + P1.card := by
        rw [crossEdges_to_cycle_image]
        have hsum1 : ∑ u ∈ R, degC u ≤ ∑ u ∈ R, (4 + if u ∈ P0 ∪ P1 then 1 else 0) :=
          Finset.sum_le_sum hdeg_le
        have hsum2 : ∑ u ∈ R, (4 + if u ∈ P0 ∪ P1 then 1 else 0) = 24 + (P0 ∪ P1).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
              Finset.sum_const, smul_eq_mul, mul_one]
          have hf : R.filter (fun u => u ∈ P0 ∪ P1) = P0 ∪ P1 := by
            ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hu; rcases Finset.mem_union.mp hu with h0 | h1
            · exact (Finset.mem_filter.mp h0).1
            · exact (Finset.mem_filter.mp h1).1
          rw [hf]; omega
        rw [Finset.card_union_of_disjoint hdisjP] at hsum2
        change ∑ u ∈ R, degC u ≤ 24 + P0.card + P1.card
        omega
      -- Helper: `P0` is independent (`u ~ φ 0, v ~ φ 4`, 6-edge arc `4→5→6→7→8→9→0` + `u ~ v` = `C_9`)!
      have hP0_ind : ∀ u ∈ P0, ∀ v ∈ P0, ¬ H.Adj u v := by
        intro u hu v hv huv
        have hne : u ≠ v := H.ne_of_adj huv
        have huR := (Finset.mem_filter.mp hu).1
        have hvR := (Finset.mem_filter.mp hv).1
        have hu0 : H.Adj u (φ 0) := by
          have : (0 : Fin 10) ∈ Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i)) := by
            rw [(Finset.mem_filter.mp hu).2]; decide
          exact (Finset.mem_filter.mp this).2
        have hv4 : H.Adj v (φ 4) := by
          have : (4 : Fin 10) ∈ Finset.univ.filter (fun i : Fin 10 => H.Adj v (φ i)) := by
            rw [(Finset.mem_filter.mp hv).2]; decide
          exact (Finset.mem_filter.mp this).2
        apply hno9
        let off : Fin 9 → Fin 10 := ![0, 0, 4, 5, 6, 7, 8, 9, 0]
        let f : Fin 9 → W := fun k => if k.val = 0 then u else if k.val = 1 then v else φ (off k)
        have huC : ∀ j : Fin 10, φ j ≠ u := fun j heq =>
          (Finset.mem_sdiff.mp huR).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        have hvC : ∀ j : Fin 10, φ j ≠ v := fun j heq =>
          (Finset.mem_sdiff.mp hvR).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) f
        · intro a b hab
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · exact Fin.ext (ha0.trans hb0.symm)
          · by_cases hb1 : b.val = 1
            · simp only [f, ha0, hb1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab hne
            · simp only [f, ha0, hb0, hb1, ↓reduceIte] at hab; exact absurd hab.symm (huC _)
          · by_cases ha1 : a.val = 1
            · simp only [f, hb0, ha1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab.symm hne
            · simp only [f, ha0, hb0, ha1, ↓reduceIte] at hab; exact absurd hab (huC _)
          · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
            · exact Fin.ext (ha1.trans hb1.symm)
            · simp only [f, hb0, ha1, hb1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab.symm (hvC _)
            · simp only [f, ha0, ha1, hb1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab (hvC _)
            · simp only [f, ha0, hb0, ha1, hb1, ↓reduceIte] at hab
              have hoff : ∀ x y : Fin 9, x.val ≠ 0 → x.val ≠ 1 → y.val ≠ 0 → y.val ≠ 1 → off x = off y → x = y := by decide
              exact hoff a b ha0 ha1 hb0 hb1 (φ.injective hab)
        · intro k
          have hstep : ∀ a : Fin 10, H.Adj (φ a) (φ (a + 1)) := fun a =>
            φ.toHom.map_rel (by rw [cycleGraph_adj]; right; simp)
          fin_cases k <;> dsimp [f, off]
          · exact huv
          · exact hv4
          · exact hstep 4
          · exact hstep 5
          · exact hstep 6
          · exact hstep 7
          · exact hstep 8
          · exact hstep 9
          · exact hu0.symm
      -- Helper: `P1` is independent (`u ~ φ 1, v ~ φ 5`, 6-edge arc `5→6→7→8→9→0→1` + `u ~ v` = `C_9`)!
      have hP1_ind : ∀ u ∈ P1, ∀ v ∈ P1, ¬ H.Adj u v := by
        intro u hu v hv huv
        have hne : u ≠ v := H.ne_of_adj huv
        have huR := (Finset.mem_filter.mp hu).1
        have hvR := (Finset.mem_filter.mp hv).1
        have hu1 : H.Adj u (φ 1) := by
          have : (1 : Fin 10) ∈ Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i)) := by
            rw [(Finset.mem_filter.mp hu).2]; decide
          exact (Finset.mem_filter.mp this).2
        have hv5 : H.Adj v (φ 5) := by
          have : (5 : Fin 10) ∈ Finset.univ.filter (fun i : Fin 10 => H.Adj v (φ i)) := by
            rw [(Finset.mem_filter.mp hv).2]; decide
          exact (Finset.mem_filter.mp this).2
        apply hno9
        let off : Fin 9 → Fin 10 := ![0, 0, 5, 6, 7, 8, 9, 0, 1]
        let f : Fin 9 → W := fun k => if k.val = 0 then u else if k.val = 1 then v else φ (off k)
        have huC : ∀ j : Fin 10, φ j ≠ u := fun j heq =>
          (Finset.mem_sdiff.mp huR).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        have hvC : ∀ j : Fin 10, φ j ≠ v := fun j heq =>
          (Finset.mem_sdiff.mp hvR).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) f
        · intro a b hab
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · exact Fin.ext (ha0.trans hb0.symm)
          · by_cases hb1 : b.val = 1
            · simp only [f, ha0, hb1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab hne
            · simp only [f, ha0, hb0, hb1, ↓reduceIte] at hab; exact absurd hab.symm (huC _)
          · by_cases ha1 : a.val = 1
            · simp only [f, hb0, ha1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab.symm hne
            · simp only [f, ha0, hb0, ha1, ↓reduceIte] at hab; exact absurd hab (huC _)
          · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
            · exact Fin.ext (ha1.trans hb1.symm)
            · simp only [f, hb0, ha1, hb1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab.symm (hvC _)
            · simp only [f, ha0, ha1, hb1, one_ne_zero, ↓reduceIte] at hab; exact absurd hab (hvC _)
            · simp only [f, ha0, hb0, ha1, hb1, ↓reduceIte] at hab
              have hoff : ∀ x y : Fin 9, x.val ≠ 0 → x.val ≠ 1 → y.val ≠ 0 → y.val ≠ 1 → off x = off y → x = y := by decide
              exact hoff a b ha0 ha1 hb0 hb1 (φ.injective hab)
        · intro k
          have hstep : ∀ a : Fin 10, H.Adj (φ a) (φ (a + 1)) := fun a =>
            φ.toHom.map_rel (by rw [cycleGraph_adj]; right; simp)
          fin_cases k <;> dsimp [f, off]
          · exact huv
          · exact hv5
          · exact hstep 5
          · exact hstep 6
          · exact hstep 7
          · exact hstep 8
          · exact hstep 9
          · exact hstep 0
          · exact hu1.symm
      -- Helper: NO `u ∈ P0` and `v ∈ P1` share a common neighbor `w ∈ R`!
      have hno_common : ∀ u ∈ P0, ∀ v ∈ P1, ∀ w ∈ R, ¬ (H.Adj u w ∧ H.Adj v w) := by
        intro u hu v hv w hw ⟨huw, hvw⟩
        have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjP hu (h ▸ hv)
        have huw_ne : u ≠ w := H.ne_of_adj huw
        have hvw_ne : v ≠ w := H.ne_of_adj hvw
        have huR := (Finset.mem_filter.mp hu).1
        have hvR := (Finset.mem_filter.mp hv).1
        have hu0 : H.Adj u (φ 0) := by
          have : (0 : Fin 10) ∈ Finset.univ.filter (fun i : Fin 10 => H.Adj u (φ i)) := by
            rw [(Finset.mem_filter.mp hu).2]; decide
          exact (Finset.mem_filter.mp this).2
        have hv5 : H.Adj v (φ 5) := by
          have : (5 : Fin 10) ∈ Finset.univ.filter (fun i : Fin 10 => H.Adj v (φ i)) := by
            rw [(Finset.mem_filter.mp hv).2]; decide
          exact (Finset.mem_filter.mp this).2
        apply hno9
        let off : Fin 9 → Fin 10 := ![0, 0, 0, 5, 4, 3, 2, 1, 0]
        let f : Fin 9 → W := fun k =>
          if k.val = 0 then u else if k.val = 1 then w else if k.val = 2 then v else φ (off k)
        have huC : ∀ j : Fin 10, φ j ≠ u := fun j heq =>
          (Finset.mem_sdiff.mp huR).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        have hvC : ∀ j : Fin 10, φ j ≠ v := fun j heq =>
          (Finset.mem_sdiff.mp hvR).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        have hwC : ∀ j : Fin 10, φ j ≠ w := fun j heq =>
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
        apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) f
        · intro a b hab
          by_cases ha3 : a.val < 3 <;> by_cases hb3 : b.val < 3
          · have h1 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
            have h2 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
            rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
            · exact Fin.ext (ha.trans hb.symm)
            · simp only [f, ha, hb, ↓reduceIte, one_ne_zero] at hab; exact absurd hab huw_ne
            · simp only [f, ha, hb, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab; exact absurd hab huv
            · simp only [f, ha, hb, ↓reduceIte, one_ne_zero] at hab; exact absurd hab.symm huw_ne
            · exact Fin.ext (ha.trans hb.symm)
            · simp only [f, ha, hb, ↓reduceIte, one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab; exact absurd hab.symm hvw_ne
            · simp only [f, ha, hb, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab; exact absurd hab.symm huv
            · simp only [f, ha, hb, ↓reduceIte, one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab; exact absurd hab hvw_ne
            · exact Fin.ext (ha.trans hb.symm)
          · have hfb : f b = φ (off b) := by simp only [f, if_neg (by omega : b.val ≠ 0), if_neg (by omega : b.val ≠ 1), if_neg (by omega : b.val ≠ 2)]
            rw [hfb] at hab
            have h1 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
            rcases h1 with ha | ha | ha
            · simp only [f, ha, ↓reduceIte] at hab; exact absurd hab.symm (huC _)
            · simp only [f, ha, one_ne_zero, ↓reduceIte] at hab; exact absurd hab.symm (hwC _)
            · simp only [f, ha, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hab; exact absurd hab.symm (hvC _)
          · have hfa : f a = φ (off a) := by simp only [f, if_neg (by omega : a.val ≠ 0), if_neg (by omega : a.val ≠ 1), if_neg (by omega : a.val ≠ 2)]
            rw [hfa] at hab
            have h2 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
            rcases h2 with hb | hb | hb
            · simp only [f, hb, ↓reduceIte] at hab; exact absurd hab (huC _)
            · simp only [f, hb, one_ne_zero, ↓reduceIte] at hab; exact absurd hab (hwC _)
            · simp only [f, hb, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hab; exact absurd hab (hvC _)
          · have hfa : f a = φ (off a) := by simp only [f, if_neg (by omega : a.val ≠ 0), if_neg (by omega : a.val ≠ 1), if_neg (by omega : a.val ≠ 2)]
            have hfb : f b = φ (off b) := by simp only [f, if_neg (by omega : b.val ≠ 0), if_neg (by omega : b.val ≠ 1), if_neg (by omega : b.val ≠ 2)]
            rw [hfa, hfb] at hab
            have hoff : ∀ x y : Fin 9, ¬ x.val < 3 → ¬ y.val < 3 → off x = off y → x = y := by decide
            exact hoff a b ha3 hb3 (φ.injective hab)
        · intro k
          have hstep : ∀ a : Fin 10, H.Adj (φ a) (φ (a + 1)) := fun a =>
            φ.toHom.map_rel (by rw [cycleGraph_adj]; right; simp)
          fin_cases k <;> dsimp [f, off]
          · exact huw
          · exact hvw.symm
          · exact hv5
          · exact (hstep 4).symm
          · exact (hstep 3).symm
          · exact (hstep 2).symm
          · exact (hstep 1).symm
          · exact (hstep 0).symm
          · exact hu0.symm
      -- Bound `orderedEdgesIn H R` using the independent sets `P0`, `P1` and `hno_common`!
      have hP0_sub : P0 ⊆ R := Finset.filter_subset _ _
      have hP1_sub : P1 ⊆ R := Finset.filter_subset _ _
      have hPsum_le : P0.card + P1.card ≤ 6 := by
        rw [← Finset.card_union_of_disjoint hdisjP]
        have := Finset.card_le_card (Finset.union_subset hP0_sub hP1_sub); omega
      -- Missing ordered pairs in `R.offDiag`: at least `P0.card*(P0.card-1) + P1.card*(P1.card-1)`!
      have hordR_indep : orderedEdgesIn H R + P0.card * (P0.card - 1) + P1.card * (P1.card - 1) ≤ 30 := by
        let E := (R ×ˢ R).filter (fun p => H.Adj p.1 p.2)
        have hsub : E ∪ P0.offDiag ∪ P1.offDiag ⊆ R.offDiag := by
          intro ⟨a, b⟩ h
          rcases Finset.mem_union.mp h with h1 | hP1m
          · rcases Finset.mem_union.mp h1 with hEm | hP0m
            · have ha := Finset.mem_product.mp (Finset.mem_filter.mp hEm).1
              exact Finset.mem_offDiag.mpr ⟨ha.1, ha.2, H.ne_of_adj (Finset.mem_filter.mp hEm).2⟩
            · have ha := Finset.mem_offDiag.mp hP0m
              exact Finset.mem_offDiag.mpr ⟨hP0_sub ha.1, hP0_sub ha.2.1, ha.2.2⟩
          · have ha := Finset.mem_offDiag.mp hP1m
            exact Finset.mem_offDiag.mpr ⟨hP1_sub ha.1, hP1_sub ha.2.1, ha.2.2⟩
        have hd1 : Disjoint E P0.offDiag := by
          rw [Finset.disjoint_left]; intro ⟨a, b⟩ hE h0
          exact hP0_ind a (Finset.mem_offDiag.mp h0).1 b (Finset.mem_offDiag.mp h0).2.1 (Finset.mem_filter.mp hE).2
        have hd2 : Disjoint (E ∪ P0.offDiag) P1.offDiag := by
          rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 hP1m
          rcases Finset.mem_union.mp h1 with hE | hP0m
          · exact hP1_ind a (Finset.mem_offDiag.mp hP1m).1 b (Finset.mem_offDiag.mp hP1m).2.1 (Finset.mem_filter.mp hE).2
          · exact Finset.disjoint_left.mp hdisjP (Finset.mem_offDiag.mp hP0m).1 (Finset.mem_offDiag.mp hP1m).1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.offDiag_card R, Finset.offDiag_card P0, Finset.offDiag_card P1] at hcard
        have hm0 : P0.card * P0.card - P0.card = P0.card * (P0.card - 1) := by
          cases hc : P0.card with | zero => simp | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
        have hm1 : P1.card * P1.card - P1.card = P1.card * (P1.card - 1) := by
          cases hc : P1.card with | zero => simp | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
        have hR6 : R.card = 6 := by omega
        rw [hm0, hm1, hR6] at hcard
        change E.card + P0.card * (P0.card - 1) + P1.card * (P1.card - 1) ≤ 30
        omega
      by_cases hboth : P0.Nonempty ∧ P1.Nonempty
      · -- Both `P0` and `P1` nonempty! If `P0.card + P1.card = 6`, `hordR_indep` ALREADY gives `≤ 18`!
        by_cases h6 : P0.card + P1.card = 6
        · have hmin6 : 12 ≤ P0.card * (P0.card - 1) + P1.card * (P1.card - 1) := by
            have hP1_eq : P1.card = 6 - P0.card := by omega
            rw [hP1_eq]
            have : P0.card = 1 ∨ P0.card = 2 ∨ P0.card = 3 ∨ P0.card = 4 ∨ P0.card = 5 := by
              have := Finset.card_pos.mpr hboth.1; have := Finset.card_pos.mpr hboth.2; omega
            rcases this with h | h | h | h | h <;> rw [h] <;> omega
          omega
        · -- `P0.card + P1.card ≤ 5`: pick `u ∈ P0, v ∈ P1`, at least `4` non-edges between `{u, v}` and `R \ {u, v}`!
          obtain ⟨u, hu⟩ := hboth.1
          obtain ⟨v, hv⟩ := hboth.2
          have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjP hu (h ▸ hv)
          let R' := (R.erase u).erase v
          have hR'card : R'.card = 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hP1_sub hv⟩),
                Finset.card_erase_of_mem (hP0_sub hu)]; omega
          have hordR_le22 : orderedEdgesIn H R ≤ 22 := by
            let M := R'.biUnion (fun w => if H.Adj u w then {(v, w), (w, v)} else {(u, w), (w, u)})
            have hMcard : M.card = 8 := by
              rw [Finset.card_biUnion]
              · calc ∑ w ∈ R', (if H.Adj u w then ({(v, w), (w, v)} : Finset (W × W)) else {(u, w), (w, u)}).card
                    = ∑ _w ∈ R', 2 := Finset.sum_congr rfl fun w hw => by
                      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
                      split_ifs
                      · exact Finset.card_pair (fun h => hwv (Prod.mk.inj h).1.symm)
                      · exact Finset.card_pair (fun h => hwu (Prod.mk.inj h).1.symm)
                  _ = 8 := by rw [Finset.sum_const, hR'card]; rfl
              · intro w1 hw1 w2 hw2 hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
                dsimp only at h1 h2
                have hw1u : w1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).1
                have hw1v : w1 ≠ v := (Finset.mem_erase.mp hw1).1
                have hw2u : w2 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2).2).1
                have hw2v : w2 ≠ v := (Finset.mem_erase.mp hw2).1
                split_ifs at h1 h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 <;>
                  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
                  simp_all
            have hdisjM : Disjoint ((R ×ˢ R).filter (fun p => H.Adj p.1 p.2)) M := by
              rw [Finset.disjoint_left]; intro ⟨a, b⟩ hE hMm
              have hadj := (Finset.mem_filter.mp hE).2
              obtain ⟨w, hw, hwm⟩ := Finset.mem_biUnion.mp hMm
              have hwR : w ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
              split_ifs at hwm with huw
              · have hnvw : ¬ H.Adj v w := fun hvw => hno_common u hu v hv w hwR ⟨huw, hvw⟩
                simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hwm
                rcases hwm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnvw hadj
                · exact hnvw hadj.symm
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hwm
                rcases hwm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huw hadj
                · exact huw hadj.symm
            have hsubM : (R ×ˢ R).filter (fun p => H.Adj p.1 p.2) ∪ M ⊆ R.offDiag := by
              intro ⟨a, b⟩ h
              rcases Finset.mem_union.mp h with hE | hMm
              · have hp := Finset.mem_product.mp (Finset.mem_filter.mp hE).1
                exact Finset.mem_offDiag.mpr ⟨hp.1, hp.2, H.ne_of_adj (Finset.mem_filter.mp hE).2⟩
              · obtain ⟨w, hw, hwm⟩ := Finset.mem_biUnion.mp hMm
                have hwR : w ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
                have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
                split_ifs at hwm <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hwm <;>
                  rcases hwm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Finset.mem_offDiag.mpr ⟨hP1_sub hv, hwR, hwv.symm⟩
                · exact Finset.mem_offDiag.mpr ⟨hwR, hP1_sub hv, hwv⟩
                · exact Finset.mem_offDiag.mpr ⟨hP0_sub hu, hwR, hwu.symm⟩
                · exact Finset.mem_offDiag.mpr ⟨hwR, hP0_sub hu, hwu⟩
            have hle := Finset.card_le_card hsubM
            have hR6 : R.card = 6 := by omega
            rw [Finset.card_union_of_disjoint hdisjM, Finset.offDiag_card R, hMcard, hR6] at hle
            change ((R ×ˢ R).filter (fun p => H.Adj p.1 p.2)).card ≤ 22
            omega
          omega
      · -- At least one of `P0`, `P1` is empty!
        have hzero : P0.card = 0 ∨ P1.card = 0 := by
          rw [not_and_or] at hboth
          rcases hboth with h0 | h1
          · left; exact Finset.not_nonempty_iff_eq_empty.mp h0 |> fun h => by simp [h]
          · right; exact Finset.not_nonempty_iff_eq_empty.mp h1 |> fun h => by simp [h]
        rcases hzero with h0 | h1
        · have : P1.card = 0 ∨ P1.card = 1 ∨ P1.card = 2 ∨ P1.card = 3 ∨ P1.card = 4 ∨ P1.card = 5 ∨ P1.card = 6 := by omega
          rcases this with h | h | h | h | h | h | h <;> rw [h0, h] at hordR_indep hcross_le <;> omega
        · have : P0.card = 0 ∨ P0.card = 1 ∨ P0.card = 2 ∨ P0.card = 3 ∨ P0.card = 4 ∨ P0.card = 5 ∨ P0.card = 6 := by omega
          rcases this with h | h | h | h | h | h | h <;> rw [h1, h] at hordR_indep hcross_le <;> omega
    · -- `ℓ ≥ 11` on `n = 16`!
      have h11 : 11 ≤ ℓ := by omega
      have hR_cl := orderedEdgesIn_le_clique H R
      have hcross : crossEdges H R C ≤ 3 * R.card := by
        rw [crossEdges_to_cycle_image]
        calc ∑ u ∈ R, (Finset.univ.filter (fun i : Fin ℓ => H.Adj u (φ i))).card
            ≤ ∑ _u ∈ R, 3 := Finset.sum_le_sum fun u hu => by
              have huC : ∀ j : Fin ℓ, φ j ≠ u := fun j heq =>
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩)
              exact (R3C9Thm2.ext_deg_le_three_on_shortest_long_cycle h11 hmin φ huC).1
          _ = 3 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hR_eq : R.card = 16 - ℓ := by omega
      rw [hR_eq] at hR_cl hcross
      have hnum : ∀ b : ℕ, 11 ≤ b → b ≤ 16 →
          (b * b) / 2 + 6 * (16 - b) + (16 - b) * (16 - b - 1) ≤ 130 := by
        have ht : ((List.range 17).all fun b =>
            decide (11 ≤ b → (b * b) / 2 + 6 * (16 - b) + (16 - b) * (16 - b - 1) ≤ 130)) = true := by decide
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
        intro b hb1 hb2; exact ht b (by omega) hb1
      have hbd := hnum ℓ h11 (by omega)
      omega
  · have hEG := erdos_gallai_c9 W H (fun k hk hcy => hex ⟨k, hk, hcy⟩)
    omega

/-! ### Lemma 6.2c: Hamiltonian Degree Bound & `F_0(17..21)` -/

/-- Helper: every graph on `m ≥ 3` vertices with `∀ v, m ≤ 2 * H.degree v` is Hamiltonian! -/
private lemma hamiltonian_of_dirac {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hm3 : 3 ≤ Fintype.card W)
    (hdirac : ∀ v : W, Fintype.card W ≤ 2 * H.degree v) :
    cycleGraph (Fintype.card W) ⊑ H := by
  classical
  set m := Fintype.card W with hm_def
  -- First, H is connected: any two non-adjacent vertices u, v have `|N(u)| + |N(v)| ≥ m > m - 2`, so they share a neighbor!
  have hconn : IsConnectedG H := by
    intro u v
    by_cases huv : u = v
    · subst huv
      exact ⟨[u], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, List.cons_ne_nil _ _, rfl, rfl⟩
    · by_cases hadj : H.Adj u v
      · exact ⟨[u, v], ⟨by simp [huv], List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩,
               List.cons_ne_nil _ _, rfl, rfl⟩
      · have hinter : (H.neighborFinset u ∩ H.neighborFinset v).Nonempty := by
          by_contra hempty
          have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
          have hsub : H.neighborFinset u ∪ H.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
            intro w hw
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            · intro h; subst h
              rcases Finset.mem_union.mp hw with hu' | hv'
              · exact hadj ((H.mem_neighborFinset _ _).mp hu')
              · exact H.loopless.irrefl _ ((H.mem_neighborFinset _ _).mp hv')
            · intro h; subst h
              rcases Finset.mem_union.mp hw with hu' | hv'
              · exact H.loopless.irrefl _ ((H.mem_neighborFinset _ _).mp hu')
              · exact hadj ((H.mem_neighborFinset _ _).mp hv').symm
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
          have := hdirac u; have := hdirac v; omega
        obtain ⟨w, hw⟩ := hinter
        have huw := (H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1
        have hvw := (H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).2
        refine ⟨[u, w, v], ⟨?_, ?_⟩, List.cons_ne_nil _ _, rfl, rfl⟩
        · simp [H.ne_of_adj huw, huv, (H.ne_of_adj hvw).symm]
        · exact List.isChain_cons_cons.mpr ⟨huw, List.isChain_cons_cons.mpr ⟨hvw.symm, List.isChain_singleton _⟩⟩
  -- Take a longest simple path `P` in `H`!
  have hlen_le : ∀ L : List W, IsSimplePath H L → L.length ≤ m := by
    intro L hL
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.1).symm
      _ ≤ m := Finset.card_le_univ _
  let validLens : Finset ℕ := (Finset.range (m + 1)).filter (fun k =>
    ∃ L : List W, IsSimplePath H L ∧ L.length = k)
  have h1_mem : 1 ∈ validLens := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, [v0], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩
  let p := validLens.max' ⟨1, h1_mem⟩
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem validLens ⟨1, h1_mem⟩)).2
  have hPmax : ∀ L : List W, IsSimplePath H L → L.length ≤ P.length := by
    intro L hL
    have hmem : L.length ∈ validLens := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hL)), L, hL, rfl⟩
    rw [hPlen]; exact Finset.le_max' validLens L.length hmem
  have hp_pos : 0 < P.length := by have := Finset.le_max' validLens 1 h1_mem; omega
  have hN0_in_P : ∀ w : W, H.Adj (P[0]'hp_pos) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (w :: P) := by
      refine ⟨List.nodup_cons.mpr ⟨hnot, hP.1⟩, ?_⟩
      rw [isChain_iff_get]; intro i hi; cases i with
      | zero => simpa using hadj.symm
      | succ j => simp only [List.getElem_cons_succ]; exact (isChain_iff_get P).mp hP.2 j (by simp only [List.length_cons] at hi; omega)
    have := hPmax (w :: P) hL; simp at this
  have hNl_in_P : ∀ w : W, H.Adj (P[P.length - 1]'(by omega)) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (P ++ [w]) := by
      refine ⟨List.nodup_append.mpr ⟨hP.1, List.nodup_singleton _, fun x hx y hy hxy =>
        hnot (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, ?_⟩
      rw [isChain_iff_get]; intro i hi; rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact (isChain_iff_get P).mp hP.2 i hlt
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : i + 1 - P.length = 0 := by omega
        have hi' : P[i]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
        simp only [h0, List.getElem_singleton, hi']; exact hadj
    have := hPmax (P ++ [w]) hL; simp at this
  let Iset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i + 1 < P.length, H.Adj (P[0]'hp_pos) (P[i + 1]'hi))
  let Jset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hI_card : Iset.card = H.degree (P[0]'hp_pos) := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i hi => P[i + 1]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi; obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hi; exact (H.mem_neighborFinset _ _).mpr hadj
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1 + 1, by omega⟩ : Fin P.length) = ⟨i2 + 1, by omega⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · intro w hw
      have hadj := (H.mem_neighborFinset _ _).mp hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hN0_in_P w hadj)
      have hk0 : k ≠ 0 := fun h => by subst h; exact H.loopless.irrefl _ hadj
      refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, ?_⟩
      · have hEq : P[k - 1 + 1]'(by omega) = P[k]'hk := by congr 1; omega
        rw [hEq]; exact hadj
      · congr 1; omega
  have hJ_card : Jset.card = H.degree (P[P.length - 1]'(by omega)) := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i hi => P[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi; obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hi; exact (H.mem_neighborFinset _ _).mpr hadj.symm
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, by omega⟩ : Fin P.length) = ⟨i2, by omega⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      have hadj := (H.mem_neighborFinset _ _).mp hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hNl_in_P w hadj)
      have hkl : k ≠ P.length - 1 := fun h => by subst h; exact H.loopless.irrefl _ hadj
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hadj.symm⟩, rfl⟩
  -- Pigeonhole: `Iset.card + Jset.card ≥ m ≥ P.length > P.length - 1 = (range (P.length - 1)).card` ⇒ `Iset ∩ Jset` nonempty!
  have hIJ_ne : (Iset ∩ Jset).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint Iset Jset := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    have hle := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ (Finset.range (P.length - 1)) : Iset ⊆ Finset.range (P.length - 1))
      (Finset.filter_subset _ (Finset.range (P.length - 1)) : Jset ⊆ Finset.range (P.length - 1)))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hI_card, hJ_card] at hle
    have := hdirac (P[0]'hp_pos); have := hdirac (P[P.length - 1]'(by omega)); have := hlen_le P hP; omega
  obtain ⟨i, hiIJ⟩ := hIJ_ne
  obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).1
  obtain ⟨_, hi0, hadjJ⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).2
  have hP_ge3 : 3 ≤ P.length := by
    have := hdirac (P[0]'hp_pos); have h1 : Iset.card ≤ P.length - 1 := by
      have := Finset.card_le_card (Finset.filter_subset _ (Finset.range (P.length - 1)) : Iset ⊆ Finset.range (P.length - 1))
      rwa [Finset.card_range] at this
    omega
  -- Build cycle `C = sliceFwd P 0 i ++ (sliceFwd P (i + 1) (P.length - 1)).reverse` of length `P.length`!
  let A := sliceFwd P 0 i
  let B := (sliceFwd P (i + 1) (P.length - 1)).reverse
  have hAp := sliceFwd_isSimplePath hP (a := 0) (b := i) (by omega) (by omega)
  have hBp := isSimplePath_reverse (sliceFwd_isSimplePath hP (a := i + 1) (b := P.length - 1) (by omega) (by omega))
  have hAlen : A.length = i + 1 := sliceFwd_length (by omega) (by omega)
  have hBlen : B.length = P.length - (i + 1) := by rw [List.length_reverse, sliceFwd_length (by omega) (by omega)]; omega
  have hCnd : (A ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨hAp.1, hBp.1, fun x hxA y hyB hxy => ?_⟩
    subst hxy
    obtain ⟨a, _, hai, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA
    obtain ⟨b, hbi, _, hbP, heq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_reverse.mp hyB)
    have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ := List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hClen : (A ++ B).length = P.length := by rw [List.length_append, hAlen, hBlen]; omega
  have hC : IsSimpleCycle H (A ++ B) := by
    refine ⟨by omega, hCnd, ?_⟩
    rintro ⟨k, hk⟩
    have hk' : k < (A ++ B).length := hk
    have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
    change H.Adj ((A ++ B)[k]'hk') ((A ++ B)[(k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)))
    by_cases hlast : k + 1 = (A ++ B).length
    · have hmod : (k + 1) % (A ++ B).length = 0 := by rw [hlast, Nat.mod_self]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have h0 : A[(k + 1) % (A ++ B).length]'(by omega) = P[0]'hp_pos := by
        rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
      have hBl : B[k - A.length]'(by omega) = P[i + 1]'hi1 := by
        simp only [B, List.getElem_reverse]; rw [sliceFwd_getElem (by omega) (by omega)]
        congr 1; rw [sliceFwd_length (by omega) (by omega)]; omega
      rw [h0, hBl]; exact hadjI.symm
    · have hlt : k + 1 < (A ++ B).length := by omega
      have hmod : (k + 1) % (A ++ B).length = k + 1 := Nat.mod_eq_of_lt hlt
      by_cases hk1 : k + 1 < A.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have h1' : A[(k + 1) % (A ++ B).length]'(by omega) = A[k + 1]'hk1 := by congr 1
        rw [h1']; exact (isChain_iff_get A).mp hAp.2 k hk1
      · by_cases hk2 : k + 1 = A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hAl : A[k]'(by omega) = P[i]'hi0 := by rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
          have hB0 : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = B[0]'(by omega) := by congr 1; omega
          rw [hAl, hB0]; simp only [B, List.getElem_reverse]
          rw [sliceFwd_getElem (by omega) (by omega)]
          have hidx : i + 1 + ((sliceFwd P (i + 1) (P.length - 1)).length - 1 - 0) = P.length - 1 := by
            rw [sliceFwd_length (by omega) (by omega)]; omega
          have hP' : P[i + 1 + ((sliceFwd P (i + 1) (P.length - 1)).length - 1 - 0)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1
          rw [hP']; exact hadjJ
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have h1' : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = B[(k - A.length) + 1]'(by omega) := by congr 1; omega
          rw [h1']; exact (isChain_iff_get B).mp hBp.2 (k - A.length) (by omega)
  have hCsubP : ∀ x ∈ A ++ B, x ∈ P := by
    intro x hx
    rcases List.mem_append.mp hx with hxA | hxB
    · obtain ⟨a, _, _, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA; exact List.getElem_mem haP
    · obtain ⟨b, _, _, hbP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_reverse.mp hxB); exact List.getElem_mem hbP
  -- Show `P.length = m` (else by connectivity some `w ∉ P` has a neighbor on `C = A ++ B`, giving path of length `P.length + 1`!)
  have hP_eq_m : P.length = m := by
    by_contra hlt
    have hnot_all : ∃ w : W, w ∉ P := by
      by_contra hall; push Not at hall
      have huniv : P.toFinset = Finset.univ := by ext x; simp [hall x]
      have := List.toFinset_card_of_nodup hP.1
      rw [huniv, Finset.card_univ] at this; omega
    obtain ⟨w0, hw0⟩ := hnot_all
    obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := hconn w0 (P[0]'hp_pos)
    have hex_in : ∃ k : ℕ, ∃ hk : k < Q.length, Q[k]'hk ∈ P :=
      ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) (by omega), by
        rw [← List.getLast_eq_getElem hQne, hQtl]; exact List.getElem_mem hp_pos⟩
    let k0 := Nat.find hex_in
    obtain ⟨hk0, hQk0_in⟩ := Nat.find_spec hex_in
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have : Q[0]'(by omega) = w0 := by simpa [List.head_eq_getElem_zero] using hQhd
      have hEq : Q[k0]'hk0 = Q[0]'(by omega) := by congr 1; omega
      rw [hEq, this] at hQk0_in; exact hw0 hQk0_in
    let w := Q[k0 - 1]'(by omega)
    have hw_not_P : w ∉ P := fun hmem => Nat.find_min hex_in (by omega : k0 - 1 < k0) ⟨by omega, hmem⟩
    have hwu : H.Adj w (Q[k0]'hk0) := by
      have hstep := (isChain_iff_get Q).mp hQp.2 (k0 - 1) (by omega)
      have h1 : k0 - 1 + 1 = k0 := by omega
      simpa [w, h1] using hstep
    let C := A ++ B
    have hC_eq_P : C.toFinset = P.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact List.mem_toFinset.mpr (hCsubP x (List.mem_toFinset.mp hx))
      · rw [List.toFinset_card_of_nodup hP.1, List.toFinset_card_of_nodup hC.2.1]; omega
    obtain ⟨pos, hpos, hCpos⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hC_eq_P ▸ List.mem_toFinset.mpr hQk0_in))
    let Crot : List W := (List.range C.length).map fun t => C[(pos + t) % C.length]'(Nat.mod_lt _ (by omega))
    have hCrot_len : Crot.length = C.length := by simp [Crot]
    have hCrot_nd : Crot.Nodup := by
      rw [List.nodup_iff_injective_get]; intro a b hab
      have ha : a.val < C.length := by rw [← hCrot_len]; exact a.isLt
      have hb : b.val < C.length := by rw [← hCrot_len]; exact b.isLt
      simp only [Crot, List.get_eq_getElem, List.getElem_map, List.getElem_range] at hab
      have hfin : (⟨(pos + a.val) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) =
                  ⟨(pos + b.val) % C.length, Nat.mod_lt _ (by omega)⟩ := List.nodup_iff_injective_get.mp hC.2.1 hab
      have hv := congrArg Fin.val hfin; dsimp at hv; apply Fin.ext
      by_cases h1 : pos + a.val < C.length <;> by_cases h2 : pos + b.val < C.length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hCrot_ch : Crot.IsChain H.Adj := by
      rw [isChain_iff_get]; intro t ht; rw [hCrot_len] at ht
      simp only [Crot, List.getElem_map, List.getElem_range]
      have hstep : H.Adj (C[(pos + t) % C.length]'(Nat.mod_lt _ (by omega)))
          (C[((pos + t) % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
        hC.2.2 ⟨(pos + t) % C.length, Nat.mod_lt _ (by omega)⟩
      have hmod : ((pos + t) % C.length + 1) % C.length = (pos + (t + 1)) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [hmod] using hstep
    have hw_not_Crot : w ∉ Crot := fun h => by
      obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact hw_not_P (ht ▸ hCsubP _ (List.getElem_mem _))
    have hLbig : IsSimplePath H (w :: Crot) := by
      refine ⟨List.nodup_cons.mpr ⟨hw_not_Crot, hCrot_nd⟩, ?_⟩
      rw [isChain_iff_get]; intro t ht; cases t with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Crot, List.getElem_map, List.getElem_range]
        have hmod' : pos % C.length = pos := Nat.mod_eq_of_lt hpos
        simpa [hmod', hCpos] using hwu
      | succ r =>
        simp only [List.getElem_cons_succ]
        exact (isChain_iff_get Crot).mp hCrot_ch r (by simp only [List.length_cons] at ht; omega)
    have := hPmax (w :: Crot) hLbig
    have hClen' : C.length = P.length := hClen
    simp only [List.length_cons, hCrot_len] at this; omega
  have hcopy := mkCopyCycle_of_list hC
  rwa [hClen, hP_eq_m] at hcopy

/-- **Hamiltonian Degree Bound (`exists_low_deg_of_c9_free_ge_17`):**
    Every `C_9`-free graph `H` on `m ≥ 17` vertices has a vertex of degree at most `(m + 1) / 2`! -/
theorem exists_low_deg_of_c9_free_ge_17 {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (hm17 : 17 ≤ Fintype.card W) :
    ∃ v : W, H.degree v ≤ (Fintype.card W + 1) / 2 := by
  by_contra hall; push Not at hall
  set m := Fintype.card W with hm_def
  have hdirac : ∀ v : W, m ≤ 2 * H.degree v := fun v => by have := hall v; omega
  obtain ⟨φ⟩ := hamiltonian_of_dirac H (by omega) hdirac
  have hstep : ∀ i : Fin m, H.Adj (φ i) (φ (R3C9Thm2.shiftFin (by omega) i 1)) := fun i =>
    R3C9Thm2.copy_step_shift (by omega) φ i 0 |> fun h => by simpa [R3C9Thm2.shiftFin_zero] using h
  have hstep_nat : ∀ (k : ℕ) (hk : k + 1 < m), H.Adj (φ ⟨k, by omega⟩) (φ ⟨k + 1, hk⟩) := by
    intro k hk
    have h := hstep ⟨k, by omega⟩
    have hsh : R3C9Thm2.shiftFin (by omega) (⟨k, by omega⟩ : Fin m) 1 = ⟨k + 1, hk⟩ := by
      apply Fin.ext; dsimp [R3C9Thm2.shiftFin]; exact Nat.mod_eq_of_lt hk
    rwa [hsh] at h
  have hwrap : H.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨0, by omega⟩) := by
    have h := hstep ⟨m - 1, by omega⟩
    have hsh : R3C9Thm2.shiftFin (by omega) (⟨m - 1, by omega⟩ : Fin m) 1 = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp [R3C9Thm2.shiftFin]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
    rwa [hsh] at h
  -- 1. `¬ H.Adj (φ 0) (φ (m - 8))`: else `0 → m-8 → m-7 → ... → m-1 → 0` is a `C_9`!
  have hno_m8 : ¬ H.Adj (φ ⟨0, by omega⟩) (φ ⟨m - 8, by omega⟩) := by
    intro hadj; apply hno9
    let idx : Fin 9 → ℕ := fun k => if k.val = 0 then 0 else m - 9 + k.val
    apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) (fun k => φ ⟨idx k, by dsimp [idx]; split_ifs <;> omega⟩)
    · intro a b hab
      have hv := congrArg Fin.val (φ.injective hab); dsimp [idx] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    · intro k; fin_cases k <;> dsimp [idx]
      · have h : (⟨m - 9 + 1, by omega⟩ : Fin m) = ⟨m - 8, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h]; exact hadj
      · exact hstep_nat (m - 9 + 1) (by omega)
      · exact hstep_nat (m - 9 + 2) (by omega)
      · exact hstep_nat (m - 9 + 3) (by omega)
      · exact hstep_nat (m - 9 + 4) (by omega)
      · exact hstep_nat (m - 9 + 5) (by omega)
      · exact hstep_nat (m - 9 + 6) (by omega)
      · exact hstep_nat (m - 9 + 7) (by omega)
      · have h : (⟨m - 9 + 8, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h]; exact hwrap
  -- 2. `¬ H.Adj (φ (m - 1)) (φ 7)`: else `0 → 1 → ... → 7 → m-1 → 0` is a `C_9`!
  have hno_7 : ¬ H.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨7, by omega⟩) := by
    intro hadj; apply hno9
    let idx : Fin 9 → ℕ := fun k => if k.val = 8 then m - 1 else k.val
    apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) (fun k => φ ⟨idx k, by dsimp [idx]; split_ifs <;> omega⟩)
    · intro a b hab
      have hv := congrArg Fin.val (φ.injective hab); dsimp [idx] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    · intro k; fin_cases k <;> dsimp [idx]
      · exact hstep_nat 0 (by omega)
      · exact hstep_nat 1 (by omega)
      · exact hstep_nat 2 (by omega)
      · exact hstep_nat 3 (by omega)
      · exact hstep_nat 4 (by omega)
      · exact hstep_nat 5 (by omega)
      · exact hstep_nat 6 (by omega)
      · exact hadj.symm
      · exact hwrap
  -- 3. Incompatible pair A: for `2 ≤ i ≤ m - 9`, `¬ (Adj (φ 0) (φ i) ∧ Adj (φ (m-1)) (φ (i+6)))`!
  have hpairA : ∀ (i : ℕ) (hi2 : 2 ≤ i) (him9 : i ≤ m - 9),
      ¬ (H.Adj (φ ⟨0, by omega⟩) (φ ⟨i, by omega⟩) ∧ H.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨i + 6, by omega⟩)) := by
    intro i hi2 him9 ⟨h1, h2⟩; apply hno9
    let idx : Fin 9 → ℕ := fun k => if k.val = 0 then 0 else if k.val = 8 then m - 1 else i + k.val - 1
    apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) (fun k => φ ⟨idx k, by dsimp [idx]; split_ifs <;> omega⟩)
    · intro a b hab
      have hv := congrArg Fin.val (φ.injective hab); dsimp [idx] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    · intro k; fin_cases k <;> dsimp [idx]
      · exact h1
      · exact hstep_nat i (by omega)
      · exact hstep_nat (i + 1) (by omega)
      · exact hstep_nat (i + 2) (by omega)
      · exact hstep_nat (i + 3) (by omega)
      · exact hstep_nat (i + 4) (by omega)
      · exact hstep_nat (i + 5) (by omega)
      · exact h2.symm
      · exact hwrap
  -- 4. Incompatible pair B: for `m - 7 ≤ i ≤ m - 2`, `¬ (Adj (φ 0) (φ i) ∧ Adj (φ (m-1)) (φ (i - (m - 8))))`!
  have hpairB : ∀ (i : ℕ) (hi1 : m - 7 ≤ i) (hi2 : i ≤ m - 2),
      ¬ (H.Adj (φ ⟨0, by omega⟩) (φ ⟨i, by omega⟩) ∧ H.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨i - (m - 8), by omega⟩)) := by
    intro i hi1 hi2 ⟨h1, h2⟩; apply hno9
    -- Cycle: `0 → i → i+1 → ... → m-1 → (i-(m-8)) → (i-(m-8)-1) → ... → 1 → 0` (exact 9 vertices!)
    set p := m - i with hp_def -- `2 ≤ p ≤ 7`
    let idx : ℕ → ℕ := fun k =>
      if k = 0 then 0
      else if k ≤ p then i + k - 1
      else 9 - k
    apply R3C9Thm2.mkCopyCycle (by omega : 3 ≤ 9) (fun k => φ ⟨idx k.val, by dsimp [idx]; split_ifs <;> omega⟩)
    · intro a b hab
      have hv := congrArg Fin.val (φ.injective hab); dsimp [idx] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    · intro k
      have hmod : (k.val + 1) % 9 = if k.val = 8 then 0 else k.val + 1 := by
        fin_cases k <;> decide
      by_cases hk0 : k.val = 0
      · have hnext : (k.val + 1) % 9 = 1 := by rw [hmod, if_neg (by omega)]; omega
        have hfx : idx k.val = 0 := by simp [idx, hk0]
        have hfy : idx ((k.val + 1) % 9) = i := by rw [hnext]; dsimp [idx]; split_ifs <;> omega
        simp only [hfx, hfy]; exact h1
      · by_cases hkp : k.val = p
        · have hnext : (k.val + 1) % 9 = p + 1 := by rw [hmod, if_neg (by omega)]; omega
          have hfx : idx k.val = m - 1 := by dsimp [idx]; split_ifs <;> omega
          have hfy : idx ((k.val + 1) % 9) = i - (m - 8) := by rw [hnext]; dsimp [idx]; split_ifs <;> omega
          simp only [hfx, hfy]; exact h2
        · by_cases hk8 : k.val = 8
          · have hnext : (k.val + 1) % 9 = 0 := by rw [hmod, if_pos hk8]
            have hfx : idx k.val = 1 := by dsimp [idx]; split_ifs <;> omega
            have hfy : idx ((k.val + 1) % 9) = 0 := by rw [hnext]; rfl
            simp only [hfx, hfy]; exact (hstep_nat 0 (by omega)).symm
          · have hnext : (k.val + 1) % 9 = k.val + 1 := by rw [hmod, if_neg hk8]
            by_cases hklo : k.val < p
            · have hfx : idx k.val = i + k.val - 1 := by dsimp [idx]; split_ifs <;> omega
              have hfy : idx ((k.val + 1) % 9) = (i + k.val - 1) + 1 := by rw [hnext]; dsimp [idx]; split_ifs <;> omega
              simp only [hfx, hfy]; exact hstep_nat (i + k.val - 1) (by omega)
            · have hfx : idx k.val = (9 - (k.val + 1)) + 1 := by dsimp [idx]; split_ifs <;> omega
              have hfy : idx ((k.val + 1) % 9) = 9 - (k.val + 1) := by rw [hnext]; dsimp [idx]; split_ifs <;> omega
              simp only [hfx, hfy]; exact (hstep_nat (9 - (k.val + 1)) (by omega)).symm
  -- 5. Count `deg(φ 0) + deg(φ (m-1)) ≤ 2 + 2 + (m - 4) = m`, contradicting `hall`!
  let N0 : Finset ℕ := (Finset.range m).filter (fun i => ∃ hi : i < m, H.Adj (φ ⟨0, by omega⟩) (φ ⟨i, hi⟩))
  let Nl : Finset ℕ := (Finset.range m).filter (fun j => ∃ hj : j < m, H.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨j, hj⟩))
  have hN0_deg : N0.card = H.degree (φ ⟨0, by omega⟩) := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i hi => φ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi; obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hi; exact (H.mem_neighborFinset _ _).mpr hadj
    · intro i1 _ i2 _ heq; exact congrArg Fin.val (φ.injective heq)
    · intro w hw
      have hsurj : Function.Surjective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, by simp⟩ |>.2
      obtain ⟨i, rfl⟩ := hsurj w
      exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, i.isLt, (H.mem_neighborFinset _ _).mp hw⟩, rfl⟩
  have hNl_deg : Nl.card = H.degree (φ ⟨m - 1, by omega⟩) := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j hj => φ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj; obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hj; exact (H.mem_neighborFinset _ _).mpr hadj
    · intro j1 _ j2 _ heq; exact congrArg Fin.val (φ.injective heq)
    · intro w hw
      have hsurj : Function.Surjective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, by simp⟩ |>.2
      obtain ⟨j, rfl⟩ := hsurj w
      exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, j.isLt, (H.mem_neighborFinset _ _).mp hw⟩, rfl⟩
  let A1 := N0.filter (fun i => 2 ≤ i ∧ i ≤ m - 9)
  let A2 := N0.filter (fun i => m - 7 ≤ i ∧ i ≤ m - 2)
  let B1 := Nl.filter (fun j => 8 ≤ j ∧ j ≤ m - 3)
  let B2 := Nl.filter (fun j => 1 ≤ j ∧ j ≤ 6)
  have hN0_le : N0.card ≤ 2 + A1.card + A2.card := by
    have hsub : N0 ⊆ {1, m - 1} ∪ A1 ∪ A2 := by
      intro i hi
      obtain ⟨hr, hilt, hadj⟩ := Finset.mem_filter.mp hi
      have hlt := Finset.mem_range.mp hr
      by_cases h0 : i = 0
      · exfalso; subst h0; exact H.loopless.irrefl _ hadj
      · by_cases h1 : i = 1
        · subst h1; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · by_cases hm1 : i = m - 1
          · subst hm1; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · by_cases hm8 : i = m - 8
            · exfalso; subst hm8; exact hno_m8 hadj
            · by_cases hlo : i ≤ m - 9
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega, hlo⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({1, m - 1} ∪ A1) A2
    have h3 := Finset.card_union_le ({1, m - 1} : Finset ℕ) A1
    have h4 : ({1, m - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have hNl_le : Nl.card ≤ 2 + B1.card + B2.card := by
    have hsub : Nl ⊆ {0, m - 2} ∪ B1 ∪ B2 := by
      intro j hj
      obtain ⟨hr, hjlt, hadj⟩ := Finset.mem_filter.mp hj
      have hlt := Finset.mem_range.mp hr
      by_cases hml : j = m - 1
      · exfalso; subst hml; exact H.loopless.irrefl _ hadj
      · by_cases h0 : j = 0
        · subst h0; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · by_cases hm2 : j = m - 2
          · subst hm2; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · by_cases h7 : j = 7
            · exfalso; subst h7; exact hno_7 hadj
            · by_cases hlo : j ≤ 6
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega, hlo⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega, by omega⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({0, m - 2} ∪ B1) B2
    have h3 := Finset.card_union_le ({0, m - 2} : Finset ℕ) B1
    have h4 : ({0, m - 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have hAB1 : A1.card + B1.card ≤ m - 10 := by
    have hdisj : Disjoint (A1.image (· + 6)) B1 := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hk1
      have hi1 := (Finset.mem_filter.mp hiA).1
      have hi_bd := (Finset.mem_filter.mp hiA).2
      have hj1 := (Finset.mem_filter.mp hk2).1
      exact hpairA i hi_bd.1 hi_bd.2 ⟨(Finset.mem_filter.mp hi1).2.2, (Finset.mem_filter.mp hj1).2.2⟩
    have hsub : A1.image (· + 6) ∪ B1 ⊆ Finset.Icc 8 (m - 3) := by
      intro k hk
      rcases Finset.mem_union.mp hk with h1 | h2
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp h1
        have := (Finset.mem_filter.mp hiA).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := (Finset.mem_filter.mp h2).2; exact Finset.mem_Icc.mpr this
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Icc] at hle
    omega
  have hAB2 : A2.card + B2.card ≤ 6 := by
    have hdisj : Disjoint (A2.image (· - (m - 8))) B2 := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hk1
      have hi1 := (Finset.mem_filter.mp hiA).1
      have hi_bd := (Finset.mem_filter.mp hiA).2
      have hj1 := (Finset.mem_filter.mp hk2).1
      exact hpairB i hi_bd.1 hi_bd.2 ⟨(Finset.mem_filter.mp hi1).2.2, (Finset.mem_filter.mp hj1).2.2⟩
    have hsub : A2.image (· - (m - 8)) ∪ B2 ⊆ Finset.Icc 1 6 := by
      intro k hk
      rcases Finset.mem_union.mp hk with h1 | h2
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp h1
        have := (Finset.mem_filter.mp hiA).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := (Finset.mem_filter.mp h2).2; exact Finset.mem_Icc.mpr this
    have hinj : Set.InjOn (· - (m - 8)) (A2 : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Nat.card_Icc] at hle
    omega
  have hd0 := hall (φ ⟨0, by omega⟩)
  have hdl := hall (φ ⟨m - 1, by omega⟩)
  omega

/-- Helper: deleting a vertex `v` from `H` removes at most `H.degree v` edges. -/
private lemma edgeFinset_le_induce_erase_add_deg {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    H.edgeFinset.card ≤ (H.induce ((Finset.univ.erase v : Finset W) : Set W)).edgeFinset.card + H.degree v := by
  have hord : orderedEdgesIn H Finset.univ =
      orderedEdgesIn H (Finset.univ.erase v) + 2 * crossEdges H {v} (Finset.univ.erase v) + orderedEdgesIn H {v} := by
    have hunion : {v} ∪ Finset.univ.erase v = (Finset.univ : Finset W) := Finset.insert_erase (Finset.mem_univ v)
    have hdisj : Disjoint ({v} : Finset W) (Finset.univ.erase v) := by simp
    have h1 := orderedEdgesIn_union_disj H hdisj
    rw [hunion] at h1; omega
  have h0 : orderedEdgesIn H {v} = 0 := by
    unfold orderedEdgesIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨a, b⟩ hab; simp only [Finset.mem_product, Finset.mem_singleton] at hab
    rw [hab.1, hab.2]; exact H.loopless.irrefl v
  have hcross : crossEdges H {v} (Finset.univ.erase v) ≤ H.degree v := by
    rw [crossEdges_eq_sum_deg', Finset.sum_singleton, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun w hw => (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2
  have h2 := two_mul_edgeFinset_eq_ordered H
  have hind := orderedEdgesIn_eq_two_mul_induce H (Finset.univ.erase v)
  omega

/-- **Lemma 6.2c (`f0_bound_11_to_21`):** Every `C_9`-free graph on `n` vertices (`11 ≤ n ≤ 21`)
    satisfies `H.edgeFinset.card ≤ Ftable n` (`40, 44, 48, 52, 60, 65, 74, 83, 93, 103, 114`)! -/
theorem f0_bound_11_to_21 :
    ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → 11 ≤ n → n ≤ 21 →
      ¬ (cycleGraph 9 ⊑ H) →
      H.edgeFinset.card ≤ Ftable n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ H _ hcard h11 h21 hno9
    by_cases h15 : n ≤ 15
    · rw [← hcard]; exact f0_bound_11_to_15 H hno9 (by omega) (by omega)
    · by_cases h16 : n = 16
      · subst h16; exact f0_bound_16 H hno9 hcard
      · -- `17 ≤ n ≤ 21`: delete a vertex of degree `≤ (n + 1) / 2` and apply IH!
        obtain ⟨v, hv⟩ := exists_low_deg_of_c9_free_ge_17 H hno9 (by omega)
        let S : Finset W := Finset.univ.erase v
        have hScard : Fintype.card {x // x ∈ (S : Set W)} = n - 1 := by
          simp [S, hcard]
        have hno9_S : ¬ (cycleGraph 9 ⊑ H.induce (S : Set W)) := by
          rintro ⟨φ⟩; apply hno9
          exact ⟨⟨⟨fun i => (φ i).val, fun hab => φ.toHom.map_rel hab⟩, fun a b h => φ.injective (Subtype.ext h)⟩⟩
        have hIH := ih (n - 1) (by omega) {x // x ∈ (S : Set W)} (H.induce (S : Set W)) hScard (by omega) (by omega) hno9_S
        have hdel := edgeFinset_le_induce_erase_add_deg H v
        have hstep_tab : Ftable (n - 1) + (n + 1) / 2 ≤ Ftable n := by
          have : n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcard] at hv
        change (H.induce ((Finset.univ.erase v : Finset W) : Set W)).edgeFinset.card ≤ Ftable (n - 1) at hIH
        omega


end R3C9RemainderF0
