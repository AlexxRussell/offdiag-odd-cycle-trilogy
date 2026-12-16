module

public import OffDiagTrilogy.C11ClassicalBridge

@[expose] public section

/-! Dirac's circumference bound. The longest-path and extension arguments
adapt ErdosGallaiC9. The intermediate cycle comes from the path lemma. -/
open SimpleGraph Finset
namespace C11Extremal
open Kopylov
set_option maxHeartbeats 4000000

theorem dirac_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {δ : ℕ}
    (lo : 8 ≤ δ) (hn : 2 * δ ≤ Fintype.card W)
    (h2c : IsTwoConnected H)
    (hd : ∀ x, δ ≤ deg H univ x) :
    ∃ C, IsSimpleCycle H C ∧ 2 * δ ≤ C.length := by
  classical
  -- Step 1: Choose a longest simple path `P` in `H` (`P.length ≤ Fintype.card W`)
  have hlen_le : ∀ L : List W, IsSimplePath H L → L.length ≤ Fintype.card W := by
    intro L hL
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL.1
    calc L.length = L.toFinset.card := hcard.symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  let validLens : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter (fun m =>
    ∃ L : List W, IsSimplePath H L ∧ L.length = m)
  have h1_mem : 1 ∈ validLens := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, [v0], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩
  let p := validLens.max' ⟨1, h1_mem⟩
  have hp_mem : p ∈ validLens := Finset.max'_mem validLens ⟨1, h1_mem⟩
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp hp_mem).2
  have hPmax : ∀ L : List W, IsSimplePath H L → L.length ≤ P.length := by
    intro L hL
    have hmem : L.length ∈ validLens := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hlen_le L hL), L, hL, rfl⟩
    rw [hPlen]; exact Finset.le_max' validLens L.length hmem
  have hp_pos : 0 < P.length := by
    have := Finset.le_max' validLens 1 h1_mem; omega
  -- Maximality: every neighbor of `P[0]` and `P[P.length - 1]` lies in `P`!
  have hN0_in_P : ∀ w : W, H.Adj (P[0]'hp_pos) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (w :: P) := by
      refine ⟨List.nodup_cons.mpr ⟨hnot, hP.1⟩, ?_⟩
      rw [isChain_iff_get]
      intro i hi
      cases i with
      | zero => simpa using hadj.symm
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (isChain_iff_get P).mp hP.2 j (by simp only [List.length_cons] at hi; omega)
    have := hPmax (w :: P) hL; simp at this
  have hNl_in_P : ∀ w : W, H.Adj (P[P.length - 1]'(by omega)) w → w ∈ P := by
    intro w hadj; by_contra hnot
    have hL : IsSimplePath H (P ++ [w]) := by
      refine ⟨List.nodup_append.mpr ⟨hP.1, List.nodup_singleton _, fun x hx y hy hxy =>
        hnot (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, ?_⟩
      rw [isChain_iff_get]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact (isChain_iff_get P).mp hP.2 i hlt
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : i + 1 - P.length = 0 := by omega
        have hi' : P[i]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
        simp only [h0, List.getElem_singleton, hi']; exact hadj
    have := hPmax (P ++ [w]) hL; simp at this
  have d0 : δ ≤ deg H P.toFinset (P[0]'hp_pos) := by
    apply (hd _).trans
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hN0_in_P x (mem_filter.mp hx).2),(mem_filter.mp hx).2⟩
  have dl : δ ≤ deg H P.toFinset (P[P.length-1]'(by omega)) := by
    apply (hd _).trans
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hNl_in_P x (mem_filter.mp hx).2),(mem_filter.mp hx).2⟩
  have len := d0.trans (deg_le H _ _)
  rw [List.toFinset_card_of_nodup hP.1] at len
  obtain ⟨C,hC,b⟩ := path_lemma_k (k := 2*δ) h2c hP (by omega) (by omega) (by omega)
  refine ⟨C,hC,?_⟩
  by_contra! lt
  have hp_pos : 0 < C.length := by omega
  have hnot_all : ∃ w : W, w ∉ C := by
    by_contra hall; push Not at hall
    have huniv : C.toFinset = Finset.univ := by ext x; simp [hall x]
    have := List.toFinset_card_of_nodup hC.2.1
    rw [huniv, Finset.card_univ] at this; omega
  obtain ⟨w0, hw0⟩ := hnot_all
  obtain ⟨Q, hQp, hQne, hQhd, hQtl⟩ := h2c.1 w0 (C[0]'hp_pos)
  have hex_in : ∃ k : ℕ, ∃ hk : k < Q.length, Q[k]'hk ∈ C :=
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
  have hw_not_P : w ∉ C := fun hmem =>
    Nat.find_min hex_in (by omega : k0 - 1 < k0) ⟨by omega, hmem⟩
  have hwu : H.Adj w (Q[k0]'hk0) := by
    have hstep := (isChain_iff_get Q).mp hQp.2 (k0 - 1) (by omega)
    have h1 : k0 - 1 + 1 = k0 := by omega
    simpa [w, h1] using hstep
  obtain ⟨pos, hpos, hCpos⟩ := List.mem_iff_getElem.mp hQk0_in
  -- Rotate `C` to start at `pos`, and prepend `w` to get a simple path of length `C.length + 1 > P.length`!
  let Crot : List W := (List.range C.length).map fun t => C[(pos + t) % C.length]'(Nat.mod_lt _ (by omega))
  have hCrot_len : Crot.length = C.length := by simp [Crot]
  have hCrot_mem : ∀ x ∈ Crot, x ∈ C := by
    intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact List.getElem_mem _
  have hCrot_nd : Crot.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hab
    have ha : a.val < C.length := by rw [← hCrot_len]; exact a.isLt
    have hb : b.val < C.length := by rw [← hCrot_len]; exact b.isLt
    simp only [Crot, List.get_eq_getElem, List.getElem_map, List.getElem_range] at hab
    have hfin : (⟨(pos + a.val) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) =
                ⟨(pos + b.val) % C.length, Nat.mod_lt _ (by omega)⟩ :=
      List.nodup_iff_injective_get.mp hC.2.1 hab
    have hv := congrArg Fin.val hfin; dsimp at hv
    apply Fin.ext
    by_cases h1 : pos + a.val < C.length <;> by_cases h2 : pos + b.val < C.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hCrot_ch : Crot.IsChain H.Adj := by
    rw [isChain_iff_get]
    intro t ht
    rw [hCrot_len] at ht
    simp only [Crot, List.getElem_map, List.getElem_range]
    have hstep := hC.2.2 ⟨(pos + t) % C.length, Nat.mod_lt _ (by omega)⟩
    have hmod : ((pos + t) % C.length + 1) % C.length = (pos + (t + 1)) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    simpa [hmod] using hstep
  have hw_not_Crot : w ∉ Crot := fun h => hw_not_P (hCrot_mem w h)
  have hLbig : IsSimplePath H (w :: Crot) := by
    refine ⟨List.nodup_cons.mpr ⟨hw_not_Crot, hCrot_nd⟩, ?_⟩
    rw [isChain_iff_get]
    intro t ht
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Crot, List.getElem_map, List.getElem_range]
      have hmod' : pos % C.length = pos := Nat.mod_eq_of_lt hpos
      simpa [hmod', hCpos] using hwu
    | succ m =>
      simp only [List.getElem_cons_succ]
      exact (isChain_iff_get Crot).mp hCrot_ch m (by simp only [List.length_cons] at ht; omega)
  have := hPmax (w :: Crot) hLbig
  simp only [List.length_cons, hCrot_len] at this; omega

end C11Extremal
