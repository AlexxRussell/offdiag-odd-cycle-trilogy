module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

/-! Kopylov's path lemma at threshold eleven. The simple-path and minimal
bridge-chain construction is adapted from ErdosGallaiC9. The path here has
prescribed endpoints. Their degrees count only neighbors on the path. -/
open SimpleGraph
namespace C11Extremal.Kopylov
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-- A simple cycle in `H` represented as a `List W` of length `≥ 3`. -/
def IsSimpleCycle {W : Type} (H : SimpleGraph W) (C : List W) : Prop :=
  ∃ hlen : 3 ≤ C.length, C.Nodup ∧
  ∀ i : Fin C.length, H.Adj (C.get i) (C.get ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩)

/-- Helper: `IsChain H.Adj` on `List W` is equivalent to consecutive `get` adjacency. -/
lemma isChain_iff_get {W : Type} {H : SimpleGraph W} (L : List W) :
    L.IsChain H.Adj ↔ ∀ (i : ℕ) (hi : i + 1 < L.length), H.Adj (L[i]) (L[i + 1]) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      simp only [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ j => exact hrest j (by simpa using hi)
      · intro hall
        exact ⟨hall 0 (by simp), fun j hj => hall (j + 1) (by simpa using hj)⟩

/-- Helper: reverse of a simple path is a simple path. -/
lemma isSimplePath_reverse {W : Type} {H : SimpleGraph W} {L : List W} (hL : IsSimplePath H L) :
    IsSimplePath H L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hget := (isChain_iff_get L).mp hL.2 (L.length - 1 - (i + 1)) (by omega)
  have h1 : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [h1] using hget.symm

/-- Helper: slicing a simple path `P` from index `a` to `b` (`a ≤ b < P.length`) gives a simple path. -/
def sliceFwd {W : Type} (P : List W) (a b : ℕ) : List W :=
  (P.drop a).take (b - a + 1)

lemma sliceFwd_length {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    (sliceFwd P a b).length = b - a + 1 := by
  simp only [sliceFwd, List.length_take, List.length_drop]; omega

lemma sliceFwd_getElem {W : Type} {P : List W} {a b i : ℕ} (hab : a ≤ b) (hb : b < P.length)
    (hi : i < (sliceFwd P a b).length) :
    (sliceFwd P a b)[i] = P[a + i]'(by rw [sliceFwd_length hab hb] at hi; omega) := by
  simp only [sliceFwd, List.getElem_take, List.getElem_drop]

lemma mem_sliceFwd_iff {W : Type} {P : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < P.length)
    {x : W} :
    x ∈ sliceFwd P a b ↔ ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < P.length, P[i]'hi = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [sliceFwd_getElem hab hb hj]
    rw [sliceFwd_length hab hb] at hj
    exact ⟨a + j, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, hai, hib, hi, rfl⟩
    refine ⟨i - a, ?_, ?_⟩
    · rw [sliceFwd_length hab hb]; omega
    · rw [sliceFwd_getElem hab hb]
      congr 1; omega

lemma sliceFwd_isSimplePath {W : Type} {H : SimpleGraph W} {P : List W}
    (hP : IsSimplePath H P) {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    IsSimplePath H (sliceFwd P a b) := by
  refine ⟨hP.1.drop.take, ?_⟩
  rw [isChain_iff_get]
  intro i hi
  rw [sliceFwd_getElem hab hb (by omega), sliceFwd_getElem hab hb hi]
  rw [sliceFwd_length hab hb] at hi
  have h := (isChain_iff_get P).mp hP.2 (a + i) (by omega)
  simpa [Nat.add_assoc] using h

/-- Concatenate two simple paths sharing ONLY their joining endpoint `L1.getLast = L2.head`. -/
lemma isSimplePath_append_tail {W : Type} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ [])
    (hjoin : L1.getLast hne1 = L2.head hne2)
    (hdisj : ∀ x ∈ L1, x ∈ L2.tail → False) :
    IsSimplePath H (L1 ++ L2.tail) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1.1, h2.1.tail, fun x hx1 y hy2 hxy => hdisj x hx1 (hxy ▸ hy2)⟩
  · rw [isChain_iff_get]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L1).mp h1.2 i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast : L1[i]'(by omega) = L1.getLast hne1 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast, hjoin]
        have hlen2 : 1 < L2.length := by
          have := @List.length_tail W L2; omega
        have hidx : i + 1 - L1.length = 0 := by omega
        simp only [hidx, List.getElem_tail]
        have hhd : L2.head hne2 = L2[0]'(by omega) := List.head_eq_getElem_zero hne2
        rw [hhd]
        exact (isChain_iff_get L2).mp h2.2 0 hlen2
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep := (isChain_iff_get L2).mp h2.2 (i - L1.length + 1) (by
          have := @List.length_tail W L2; omega)
        have hidx1 : i + 1 - L1.length + 1 = i - L1.length + 1 + 1 := by omega
        simpa [hidx1] using hstep

/-- Build a simple cycle from two internally-disjoint simple paths `L1, L2` with the same
    start `s` and end `t` (`L1.length + L2.length ≥ 5`). -/
lemma isSimpleCycle_of_two_paths {W : Type} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : IsSimplePath H L1) (h2 : IsSimplePath H L2)
    (h1len : 2 ≤ L1.length) (h2len : 2 ≤ L2.length)
    (hlen5 : 5 ≤ L1.length + L2.length)
    (hstart : L1[0]'(by omega) = L2[0]'(by omega))
    (hend : L1[L1.length - 1]'(by omega) = L2[L2.length - 1]'(by omega))
    (hint : ∀ x ∈ L1, ∀ (j : ℕ), 0 < j → ∀ (hj2 : j + 1 < L2.length), L2[j]'(by omega) ≠ x) :
    IsSimpleCycle H (L1 ++ (L2.reverse.tail.take (L2.length - 2))) := by
  let M := L2.reverse.tail.take (L2.length - 2)
  have hMlen : M.length = L2.length - 2 := by
    simp only [M, List.length_take, List.length_tail, List.length_reverse]; omega
  have hMget : ∀ (k : ℕ) (hk : k < M.length),
      M[k]'hk = L2[L2.length - 2 - k]'(by omega) := by
    intro k hk
    simp only [M, List.getElem_take, List.getElem_tail, List.getElem_reverse]
    congr 1; omega
  have hMnodup : M.Nodup := (List.nodup_reverse.mpr h2.1).tail.take
  have hMdisj : ∀ x ∈ L1, x ∉ M := by
    intro x hx1 hxM
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxM
    rw [hMget k hk] at hkx
    exact hint x hx1 (L2.length - 2 - k) (by omega) (by omega) hkx
  have hCnodup : (L1 ++ M).Nodup :=
    List.nodup_append.mpr ⟨h1.1, hMnodup, fun x hx1 y hyM hxy => hMdisj x hx1 (hxy ▸ hyM)⟩
  have hClen : (L1 ++ M).length = L1.length + L2.length - 2 := by
    rw [List.length_append, hMlen]; omega
  refine ⟨by change 3 ≤ (L1 ++ M).length; omega, hCnodup, ?_⟩
  rintro ⟨iv, hiv⟩
  have hiv' : iv < (L1 ++ M).length := hiv
  change H.Adj ((L1 ++ M)[iv]'hiv')
    ((L1 ++ M)[(iv + 1) % (L1 ++ M).length]'(Nat.mod_lt _ (by omega)))
  have hlen_app : (L1 ++ M).length = L1.length + M.length := List.length_append
  by_cases hM0 : M.length = 0
  · -- L2.length = 2, so L2 = [s, t] and H.Adj s t directly!
    have hL2_2 : L2.length = 2 := by omega
    have hst : H.Adj (L1[0]'(by omega)) (L1[L1.length - 1]'(by omega)) := by
      rw [hstart, hend]
      have hstep := (isChain_iff_get L2).mp h2.2 0 (by omega)
      have h1' : L2[L2.length - 1]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']; exact hstep
    have hi_lt1 : iv < L1.length := by omega
    by_cases hlast : iv + 1 = L1.length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlen_app, hM0, add_zero, hlast, Nat.mod_self]
      rw [List.getElem_append_left hi_lt1, List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      have hl : L1[iv]'hi_lt1 = L1[L1.length - 1]'(by omega) := by congr 1; omega
      rw [h0, hl]; exact hst.symm
    · have hlt : iv + 1 < L1.length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt (by omega)
      rw [List.getElem_append_left hi_lt1, List.getElem_append_left (by omega : (iv + 1) % (L1 ++ M).length < L1.length)]
      have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hlt := by congr 1
      rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hlt
  · -- M.length ≥ 1 (so L2.length ≥ 3)
    have hMpos : 0 < M.length := Nat.pos_of_ne_zero hM0
    by_cases hlast : iv + 1 = (L1 ++ M).length
    · have hmod : (iv + 1) % (L1 ++ M).length = 0 := by rw [hlast, Nat.mod_self]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have h0 : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[0]'(by omega) := by congr 1
      rw [h0, hMget (iv - L1.length) (by omega), hstart]
      have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) = L2[1]'(by omega) := by congr 1; omega
      rw [h1']
      exact ((isChain_iff_get L2).mp h2.2 0 (by omega)).symm
    · have hlt : iv + 1 < (L1 ++ M).length := by omega
      have hmod : (iv + 1) % (L1 ++ M).length = iv + 1 := Nat.mod_eq_of_lt hlt
      by_cases hi1 : iv + 1 < L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have h1' : L1[(iv + 1) % (L1 ++ M).length]'(by omega) = L1[iv + 1]'hi1 := by congr 1
        rw [h1']; exact (isChain_iff_get L1).mp h1.2 iv hi1
      · by_cases hi2 : iv + 1 = L1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast1 : L1[iv]'(by omega) = L1[L1.length - 1]'(by omega) := by congr 1; omega
          rw [hlast1, hend, hMget _ (by omega)]
          have hM0' : L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)]'(by omega) =
              L2[L2.length - 2]'(by omega) := by congr 1; omega
          rw [hM0']
          have hstep := (isChain_iff_get L2).mp h2.2 (L2.length - 2) (by omega)
          have h2' : L2.length - 2 + 1 = L2.length - 1 := by omega
          simpa [h2'] using hstep.symm
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          rw [hMget (iv - L1.length) (by omega), hMget _ (by omega)]
          have hstep := (isChain_iff_get L2).mp h2.2 (L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length)) (by omega)
          have h1' : L2[L2.length - 2 - (iv - L1.length)]'(by omega) =
              L2[L2.length - 2 - ((iv + 1) % (L1 ++ M).length - L1.length) + 1]'(by omega) := by congr 1; omega
          rw [h1']; exact hstep.symm

/-- Helper: from any walk-like list with `H.Adj` chain, extract a `Nodup` simple path with the same
    endpoints and subset of vertices. -/
lemma simplify_chain {W : Type} [DecidableEq W] {H : SimpleGraph W} :
    ∀ (L : List W) (hne : L ≠ []), L.IsChain H.Adj →
      ∃ L' : List W, IsSimplePath H L' ∧ (∀ x ∈ L', x ∈ L) ∧
        ∃ hne' : L' ≠ [], L'.head hne' = L.head hne ∧ L'.getLast hne' = L.getLast hne := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hne hch
    by_cases hnd : L.Nodup
    · exact ⟨L, ⟨hnd, hch⟩, fun _ h => h, hne, rfl, rfl⟩
    · -- Find duplicate indices `i < j` with `L[i] = L[j]`, splice out `(i, j]`!
      have hdup : ∃ i j : Fin L.length, i.val < j.val ∧ L.get i = L.get j := by
        by_contra hall; push Not at hall
        apply hnd
        rw [List.nodup_iff_injective_get]
        intro a b hab
        by_contra hneab
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hneab) with hlt | hgt
        · exact hall a b hlt hab
        · exact hall b a hgt hab.symm
      obtain ⟨i, j, hij, hEq⟩ := hdup
      let L1 := L.take (i.val + 1) ++ L.drop (j.val + 1)
      have hL1_len : L1.length < L.length := by
        simp only [L1, List.length_append, List.length_take, List.length_drop]; omega
      have hL1_ne : L1 ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [L1, List.length_append, List.length_take, List.length_drop, List.length_nil] at this
        omega
      have hL1_sub : ∀ x ∈ L1, x ∈ L := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      have hL1_head : L1.head hL1_ne = L.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        have htl : 0 < (L.take (i.val + 1)).length := by simp only [List.length_take]; omega
        simp only [L1, List.getElem_append_left htl, List.getElem_take]
      have hL1_last : L1.getLast hL1_ne = L.getLast hne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        by_cases hjend : j.val + 1 = L.length
        · have hdrop : L.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [L1, hdrop, List.append_nil, List.length_take, List.getElem_take]
          have h1 : min (i.val + 1) L.length - 1 = i.val := by omega
          have h2 : L.length - 1 = j.val := by omega
          simpa [h1, h2] using hEq
        · rw [List.getElem_append_right (by simp only [L1, List.length_append, List.length_take, List.length_drop]; omega)]
          simp only [List.getElem_drop]
          congr 1; simp only [L1, List.length_append, List.length_take, List.length_drop]; omega
      have hL1_ch : L1.IsChain H.Adj := by
        rw [isChain_iff_get]
        intro k hk
        have htlen : (L.take (i.val + 1)).length = i.val + 1 := by simp only [List.length_take]; omega
        by_cases hk1 : k + 1 < i.val + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]
          exact (isChain_iff_get L).mp hch k (by omega)
        · by_cases hk2 : k + 1 = i.val + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_take, List.getElem_drop]
            have hki : k = i.val := by omega
            have h0 : k + 1 - (L.take (i.val + 1)).length = 0 := by omega
            have hLi : L[k]'(by omega) = L[j.val]'j.isLt := by simpa [hki] using hEq
            have hLj1 : L[j.val + 1 + (k + 1 - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1]'(by simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by
              congr 1; omega
            rw [hLi, hLj1]
            exact (isChain_iff_get L).mp hch j.val (by
              simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_drop]
            have hstep := (isChain_iff_get L).mp hch (j.val + 1 + (k - (i.val + 1))) (by
              simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega)
            have h1 : j.val + 1 + (k + 1 - (L.take (i.val + 1)).length) =
                      j.val + 1 + (k - (i.val + 1)) + 1 := by omega
            have h2 : j.val + 1 + (k - (L.take (i.val + 1)).length) =
                      j.val + 1 + (k - (i.val + 1)) := by omega
            have ha1 : L[j.val + 1 + (k - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1 + (k - (i.val + 1))]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by congr 1
            have ha2 : L[j.val + 1 + (k + 1 - (L.take (i.val + 1)).length)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) =
                L[j.val + 1 + (k - (i.val + 1)) + 1]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk; omega) := by congr 1
            rw [ha1, ha2]; exact hstep
      obtain ⟨L', hL'p, hL'sub, hne', hhd', htl'⟩ := ih L1.length (by omega) L1 rfl hL1_ne hL1_ch
      exact ⟨L', hL'p, fun x hx => hL1_sub x (hL'sub x hx), hne', hhd'.trans hL1_head, htl'.trans hL1_last⟩

/-- A bridge of a simple path `P` between indices `a < b`: a simple path `B` (`B.length ≥ 2`)
    from `P[a]` to `P[b]` whose internal vertices are disjoint from `P`. -/
structure Bridge {W : Type} (H : SimpleGraph W) (P : List W) where
  a : ℕ
  b : ℕ
  ha : a < b
  hb : b < P.length
  path : List W
  hpath : IsSimplePath H path
  hlen : 2 ≤ path.length
  hstart : path[0]'(by omega) = P[a]'(by omega)
  hend : path[path.length - 1]'(by omega) = P[b]'hb
  hint : ∀ (j : ℕ), 0 < j → ∀ (_hj2 : j + 1 < path.length), path[j]'(by omega) ∉ P

/-- Bridge existence from 2-connectivity: for any internal index `0 < h < P.length - 1`,
    there exists a bridge `(a, b)` of `P` with `a < h < b`! -/
lemma exists_bridge_across {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    {h : ℕ} (hh0 : 0 < h) (hhp : h + 1 < P.length) :
    ∃ B : Bridge H P, B.a < h ∧ h < B.b := by
  classical
  have hne0 : P[0]'(by omega) ≠ P[h]'(by omega) := by
    intro heq
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨h, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hnel : P[P.length - 1]'(by omega) ≠ P[h]'(by omega) := by
    intro heq
    have hfin : (⟨P.length - 1, by omega⟩ : Fin P.length) = ⟨h, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  obtain ⟨L0, hL0p, hnh, hne0L, hhd0, htl0⟩ := h2c.2 (P[h]'(by omega)) (P[0]'(by omega)) (P[P.length - 1]'(by omega)) hne0 hnel
  -- Find the first index `q` in `L0` where `L0[q]` lies in `P[h+1..]`
  have hex_hi : ∃ q : Fin L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0.get q = P[b]'hb := by
    refine ⟨⟨L0.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne0L) (by omega)⟩, P.length - 1, by omega, by omega, ?_⟩
    simpa [List.getLast_eq_getElem] using htl0
  let q_nat := Nat.find (show ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb from by
    obtain ⟨q, b, h1, h2, h3⟩ := hex_hi; exact ⟨q.val, q.isLt, b, h1, h2, h3⟩)
  obtain ⟨hq_lt, b, hb_gt, hb_lt, hq_eq⟩ := Nat.find_spec (show ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb from by
    obtain ⟨q, b, h1, h2, h3⟩ := hex_hi; exact ⟨q.val, q.isLt, b, h1, h2, h3⟩)
  have hq_min : ∀ k < q_nat, ∀ hk : k < L0.length, ∀ b' : ℕ, h < b' → ∀ hb' : b' < P.length, L0[k]'hk ≠ P[b']'hb' := by
    intro k hk hklt b' hb' hb'lt heq
    exact Nat.find_min (show ∃ q : ℕ, ∃ hq : q < L0.length, ∃ b : ℕ, h < b ∧ ∃ hb : b < P.length, L0[q]'hq = P[b]'hb from by
      obtain ⟨q, b, h1, h2, h3⟩ := hex_hi; exact ⟨q.val, q.isLt, b, h1, h2, h3⟩) hk ⟨hklt, b', hb', hb'lt, heq⟩
  have hq_pos : 0 < q_nat := by
    by_contra h0
    have hq0 : q_nat = 0 := by omega
    have h0eq : L0[0]'(by omega) = P[0]'(by omega) := by simpa [List.head_eq_getElem_zero] using hhd0
    have hq0eq : L0[0]'(by omega) = L0[q_nat]'hq_lt := by congr 1; omega
    have heq : P[0]'(by omega) = P[b]'hb_lt := by rw [← h0eq, hq0eq, hq_eq]
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨b, hb_lt⟩ :=
      List.nodup_iff_injective_get.mp hP.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  -- Now find the LAST index `p < q_nat` where `L0[p]` lies in `P[0..h-1]`!
  let loSet : Finset ℕ := (Finset.range q_nat).filter (fun p =>
    ∃ hp : p < L0.length, ∃ a : ℕ, a < h ∧ ∃ ha : a < P.length, L0[p]'hp = P[a]'ha)
  have h0_mem : 0 ∈ loSet := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hq_pos, by omega, 0, hh0, by omega, ?_⟩
    simpa [List.head_eq_getElem_zero] using hhd0
  let p_nat := loSet.max' ⟨0, h0_mem⟩
  have hp_mem : p_nat ∈ loSet := Finset.max'_mem loSet ⟨0, h0_mem⟩
  have hp_lt_q : p_nat < q_nat := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  obtain ⟨hp_lt, a, ha_lt, ha_P, hp_eq⟩ := (Finset.mem_filter.mp hp_mem).2
  let Bpath := sliceFwd L0 p_nat q_nat
  have hBp : IsSimplePath H Bpath := sliceFwd_isSimplePath hL0p (by omega) hq_lt
  have hBlen : 2 ≤ Bpath.length := by rw [sliceFwd_length (by omega) hq_lt]; omega
  refine ⟨⟨a, b, by omega, hb_lt, Bpath, hBp, hBlen, ?_, ?_, ?_⟩, ha_lt, hb_gt⟩
  · rw [sliceFwd_getElem (by omega) hq_lt]; simpa using hp_eq
  · rw [sliceFwd_getElem (by omega) hq_lt]
    have hidx : p_nat + (Bpath.length - 1) = q_nat := by rw [sliceFwd_length (by omega) hq_lt]; omega
    simpa [hidx] using hq_eq
  · intro j hj1 hj2 hmemP
    rw [sliceFwd_getElem (by omega) hq_lt] at hmemP
    rw [sliceFwd_length (by omega) hq_lt] at hj2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmemP
    by_cases hlt : idx < h
    · have hmem : p_nat + j ∈ loSet := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, idx, hlt, hidx_lt, hidx_eq.symm⟩
      have hle := Finset.le_max' loSet (p_nat + j) hmem
      omega
    · by_cases heqh : idx = h
      · apply hnh
        have : P[h]'(by omega) = L0[p_nat + j]'(by omega) := by simpa [heqh] using hidx_eq
        rw [this]; exact List.getElem_mem _
      · exact hq_min (p_nat + j) (by omega) (by omega) idx (by omega) hidx_lt hidx_eq.symm

/-- Shortcut two intersecting bridges `B1, B2` (`B1.a < B2.b`) into a single bridge from `B1.a` to `B2.b`! -/
lemma merge_intersecting_bridges {W : Type} [DecidableEq W] {H : SimpleGraph W} {P : List W}
    (hPnd : P.Nodup) (B1 B2 : Bridge H P) (hab : B1.a < B2.b)
    {j1 j2 : ℕ} (hj1a : 0 < j1) (hj1b : j1 + 1 < B1.path.length)
    (hj2a : 0 < j2) (hj2b : j2 + 1 < B2.path.length)
    (hmeet : B1.path[j1]'(by omega) = B2.path[j2]'(by omega)) :
    ∃ B : Bridge H P, B.a = B1.a ∧ B.b = B2.b := by
  let L1 := sliceFwd B1.path 0 j1
  let L2 := sliceFwd B2.path j2 (B2.path.length - 1)
  have h1p := sliceFwd_isSimplePath B1.hpath (a := 0) (b := j1) (by omega) (by omega)
  have h2p := sliceFwd_isSimplePath B2.hpath (a := j2) (b := B2.path.length - 1) (by omega) (by omega)
  let raw := L1 ++ L2.tail
  have h1len : L1.length = j1 + 1 := sliceFwd_length (by omega) (by omega)
  have h2len : L2.length = B2.path.length - j2 := by
    rw [sliceFwd_length (by omega) (by omega)]; omega
  have hB1a_lt : B1.a < P.length := by have := B1.ha; have := B1.hb; omega
  have hraw_ne : raw ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [raw, List.length_append, h1len, List.length_nil] at this
    omega
  have hraw_ch : raw.IsChain H.Adj := by
    rw [isChain_iff_get]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L1).mp h1p.2 i hlt
    · by_cases heq : i + 1 = L1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have h1e : L1[i]'(by omega) = B1.path[j1]'(by omega) := by
          rw [sliceFwd_getElem (by omega) (by omega)]
          congr 1; omega
        have h2e : L2[i + 1 - L1.length + 1]'(by have := @List.length_tail W L2; omega) = B2.path[j2 + 1]'(by omega) := by
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
        rw [h1e, h2e, hmeet]
        exact (isChain_iff_get B2.path).mp B2.hpath.2 j2 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep := (isChain_iff_get L2).mp h2p.2 (i - L1.length + 1) (by
          have := @List.length_tail W L2; omega)
        have hidx : i + 1 - L1.length + 1 = i - L1.length + 1 + 1 := by omega
        simpa [hidx] using hstep
  obtain ⟨L', hL'p, hL'sub, hne', hhd', htl'⟩ := simplify_chain raw hraw_ne hraw_ch
  have hhd_eq : L'.head hne' = P[B1.a]'hB1a_lt := by
    rw [hhd', List.head_eq_getElem_zero]
    rw [List.getElem_append_left (by omega : 0 < L1.length)]
    rw [sliceFwd_getElem (by omega) (by omega)]; simpa using B1.hstart
  have htl_eq : L'.getLast hne' = P[B2.b]'B2.hb := by
    rw [htl', List.getLast_eq_getElem]
    have htpos : 0 < L2.tail.length := by rw [List.length_tail]; omega
    rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    simp only [List.getElem_tail]
    rw [sliceFwd_getElem (by omega) (by omega)]
    have hidx : j2 + ((raw.length - 1 - L1.length) + 1) = B2.path.length - 1 := by
      rw [show raw.length = L1.length + L2.tail.length from List.length_append, List.length_tail]; omega
    simpa [hidx] using B2.hend
  have hL'len : 2 ≤ L'.length := by
    by_contra hlt
    have h1 : L'.length = 1 := by have := List.length_pos_iff.mpr hne'; omega
    have hEq : L'.head hne' = L'.getLast hne' := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    rw [hhd_eq, htl_eq] at hEq
    have hfin : (⟨B1.a, hB1a_lt⟩ : Fin P.length) = ⟨B2.b, B2.hb⟩ :=
      List.nodup_iff_injective_get.mp hPnd hEq
    have := congrArg Fin.val hfin; dsimp at this; omega
  refine ⟨⟨B1.a, B2.b, hab, B2.hb, L', hL'p, hL'len,
    by simpa [List.head_eq_getElem_zero] using hhd_eq,
    by simpa [List.getLast_eq_getElem] using htl_eq, ?_⟩, rfl, rfl⟩
  intro j hj1 hj2 hmemP
  have hmem_raw : L'[j]'(by omega) ∈ raw := hL'sub _ (List.getElem_mem _)
  have hne_start : L'[j]'(by omega) ≠ P[B1.a]'hB1a_lt := by
    rw [← hhd_eq, List.head_eq_getElem_zero]; intro heq
    have hfin : (⟨j, by omega⟩ : Fin L'.length) = ⟨0, by omega⟩ :=
      List.nodup_iff_injective_get.mp hL'p.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hne_end : L'[j]'(by omega) ≠ P[B2.b]'B2.hb := by
    rw [← htl_eq, List.getLast_eq_getElem]; intro heq
    have hfin : (⟨j, by omega⟩ : Fin L'.length) = ⟨L'.length - 1, by omega⟩ :=
      List.nodup_iff_injective_get.mp hL'p.1 heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  rcases List.mem_append.mp hmem_raw with hL1m | hL2m
  · obtain ⟨k, _, hkj, hklt, hkeq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hL1m
    by_cases hk0 : k = 0
    · apply hne_start; rw [← hkeq]; simpa [hk0] using B1.hstart
    · exact B1.hint k (by omega) (by omega) (hkeq ▸ hmemP)
  · have hL2m' : L'[j]'(by omega) ∈ L2 := List.mem_of_mem_tail hL2m
    obtain ⟨k, hkj, hke, hklt, hkeq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hL2m'
    by_cases hkend : k = B2.path.length - 1
    · apply hne_end; rw [← hkeq]; simpa [hkend] using B2.hend
    · exact B2.hint k (by omega) (by omega) (hkeq ▸ hmemP)

/-- A valid bridge chain spanning `[r, s]`: `cs` is nonempty, starts `< r`, ends `> s`,
    and consecutive bridges overlap strictly (`cs[t+1].a < cs[t].b`). -/
def ValidBridgeChain {W : Type} {H : SimpleGraph W} {P : List W} (r s : ℕ) (cs : List (Bridge H P)) : Prop :=
  ∃ hne : 0 < cs.length,
    cs[0].a < r ∧ s < cs[cs.length - 1].b ∧
    ∀ (t : ℕ) (ht : t + 1 < cs.length), cs[t + 1].a < cs[t].b

/-- Existence of some valid bridge chain spanning `[r, s]` (`0 < r ≤ s < P.length - 1`) in a 2-connected graph. -/
lemma exists_valid_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    {r s : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length) :
    ∃ cs : List (Bridge H P), ValidBridgeChain r s cs := by
  -- Greedy step: build a chain reaching strictly further right until `b > s`!
  have hstep : ∀ (k : ℕ), ∀ (cs : List (Bridge H P)) (hne : 0 < cs.length),
      cs[0].a < r →
      (∀ (t : ℕ) (ht : t + 1 < cs.length), cs[t + 1].a < cs[t].b) →
      s + 1 - cs[cs.length - 1].b ≤ k →
      r < cs[cs.length - 1].b →
      ∃ cs' : List (Bridge H P), ValidBridgeChain r s cs' := by
    intro k
    induction k with
    | zero =>
      intro cs hne h0 hov hle _
      exact ⟨cs, hne, h0, by omega, hov⟩
    | succ k ih =>
      intro cs hne h0 hov hle hrb
      by_cases hdone : s < cs[cs.length - 1].b
      · exact ⟨cs, hne, h0, hdone, hov⟩
      · have hcur_lt : cs[cs.length - 1].b + 1 < P.length := by omega
        obtain ⟨B, hBa, hBb⟩ := exists_bridge_across h2c hP (h := cs[cs.length - 1].b) (by omega) hcur_lt
        apply ih (cs ++ [B]) (by simp)
        · rw [List.getElem_append_left hne]; exact h0
        · intro t ht
          have hlen_app : (cs ++ [B]).length = cs.length + 1 := by simp
          by_cases ht1 : t + 1 < cs.length
          · rw [List.getElem_append_left ht1, List.getElem_append_left (by omega)]
            exact hov t ht1
          · have hteq : t + 1 = cs.length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            have h0' : t + 1 - cs.length = 0 := by omega
            have hlast : cs[t]'(by omega) = cs[cs.length - 1]'(by omega) := by congr 1; omega
            simpa [h0', hlast] using hBa
        · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]; omega
        · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]; omega
  obtain ⟨B0, hB0a, hB0b⟩ := exists_bridge_across h2c hP (h := r) hr0 (by omega)
  exact hstep (s + 1 - B0.b) [B0] (by simp) (by simpa using hB0a) (fun t ht => by simp at ht) (le_refl _) (by simpa using hB0b)

/-- A minimal valid bridge chain satisfies all clean structural & internal-disjointness properties! -/
lemma exists_minimal_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    {r s : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length) :
    ∃ cs : List (Bridge H P), ∃ hne : 0 < cs.length,
      cs[0].a < r ∧ s < cs[cs.length - 1].b ∧
      (∀ (t : ℕ) (ht : t + 1 < cs.length),
        cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b) ∧
      (∀ (t : ℕ) (ht : t + 2 < cs.length), cs[t].b ≤ cs[t + 2].a) ∧
      (∀ (h2 : 1 < cs.length), r ≤ cs[1].a ∧ cs[cs.length - 2].b ≤ s) ∧
      (∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
        ∀ (j1 : ℕ), 0 < j1 → ∀ (hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
        ∀ (j2 : ℕ), 0 < j2 → ∀ (hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
        (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega)) := by
  classical
  have hex : ∃ n : ℕ, ∃ cs : List (Bridge H P), cs.length = n ∧ ValidBridgeChain r s cs := by
    obtain ⟨cs, hcs⟩ := exists_valid_bridge_chain h2c hP hr0 hrs hsp
    exact ⟨cs.length, cs, rfl, hcs⟩
  let n_min := Nat.find hex
  obtain ⟨cs, hlen, hvalid⟩ := Nat.find_spec hex
  have hmin : ∀ cs' : List (Bridge H P), ValidBridgeChain r s cs' → cs.length ≤ cs'.length := by
    intro cs' hcs'
    by_contra hlt
    exact Nat.find_min hex (by omega : cs'.length < n_min) ⟨cs', rfl, hcs'⟩
  obtain ⟨hne, hstart, hend, hov⟩ := hvalid
  -- Helper: dropping a middle slice `(i, j)` (`i < j`) when `cs[j].a < cs[i].b` shortens `cs`!
  have hno_skip : ∀ (i j : ℕ) (hj : j < cs.length) (hij : i + 2 ≤ j), (cs[i]'(by omega)).b ≤ (cs[j]'hj).a := by
    intro i j hj hij
    by_contra hlt
    let cs' := cs.take (i + 1) ++ cs.drop j
    have hcs'_len : cs'.length < cs.length := by
      simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
    have hvalid' : ValidBridgeChain r s cs' := by
      have hcs'_pos : 0 < cs'.length := by
        simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
      refine ⟨hcs'_pos, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by simp only [List.length_take]; omega)]
        simp only [List.getElem_take]; exact hstart
      · rw [List.getElem_append_right (by simp only [cs', List.length_append, List.length_take, List.length_drop]; omega)]
        simp only [List.getElem_drop]
        convert hend using 2; congr 1; simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
      · intro t ht
        have htl : (cs.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
        by_cases ht1 : t + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hov t (by omega)
        · by_cases ht2 : t + 1 = i + 1
          · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            simp only [List.getElem_take, List.getElem_drop]
            convert (show (cs[j]'hj).a < (cs[i]'(by omega)).b by omega) using 2 <;> (congr 1; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [List.getElem_drop]
            have hstep := hov (j + (t - (i + 1))) (by
              simp only [cs', List.length_append, List.length_take, List.length_drop] at ht; omega)
            convert hstep using 2 <;> (congr 1; omega)
    have := hmin cs' hvalid'; omega
  -- Helper: `1 < cs.length → r ≤ cs[1].a` (else drop `cs[0]`) and `cs[cs.length - 2].b ≤ s` (else drop last)
  have h1_ge_r : ∀ (h2 : 1 < cs.length), r ≤ cs[1].a := by
    intro h2; by_contra hlt
    let cs' := cs.tail
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨by simp [cs']; omega, ?_, ?_, ?_⟩
      · simp only [cs', List.getElem_tail]; exact show (cs[0 + 1]'(by omega)).a < r by simpa using (show cs[1].a < r by omega)
      · simp only [cs', List.getElem_tail, List.length_tail]
        convert hend using 2; congr 1; omega
      · intro t ht
        simp only [cs', List.getElem_tail, List.length_tail] at ht ⊢
        exact hov (t + 1) (by omega)
    have := hmin cs' hvalid'; simp [cs'] at this; omega
  have h2_le_s : ∀ (h2 : 1 < cs.length), cs[cs.length - 2].b ≤ s := by
    intro h2; by_contra hlt
    let cs' := cs.take (cs.length - 1)
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨by simp [cs']; omega, ?_, ?_, ?_⟩
      · simp only [cs', List.getElem_take]; exact hstart
      · simp only [cs', List.getElem_take, List.length_take]
        convert (show s < cs[cs.length - 2].b by omega) using 2; congr 1; omega
      · intro t ht
        simp only [cs', List.getElem_take, List.length_take] at ht ⊢
        exact hov t (by omega)
    have := hmin cs' hvalid'; simp [cs'] at this; omega
  -- Strict monotonicity of `a_t` and `b_t`
  have hmono : ∀ (t : ℕ) (ht : t + 1 < cs.length),
      cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b := by
    intro t ht
    refine ⟨?_, hov t ht, ?_⟩
    · by_cases ht0 : t = 0
      · subst ht0; have := h1_ge_r ht; simpa using (show cs[0].a < cs[1].a by omega)
      · have h1 := hov (t - 1) (by omega)
        have h2 := hno_skip (t - 1) (t + 1) ht (by omega)
        have heq : cs[t - 1 + 1]'(by omega) = cs[t]'(by omega) := by congr 1; omega
        rw [heq] at h1; omega
    · by_cases hlast : t + 2 = cs.length
      · have h1 := h2_le_s (by omega)
        have heq1 : cs[cs.length - 2]'(by omega) = cs[t]'(by omega) := by congr 1; omega
        have heq2 : cs[cs.length - 1]'(by omega) = cs[t + 1]'ht := by congr 1; omega
        rw [heq1] at h1; rw [heq2] at hend; omega
      · have h1 := hno_skip t (t + 2) (by omega) (by omega)
        have h2 := hov (t + 1) (by omega)
        have heq : cs[t + 1 + 1]'(by omega) = cs[t + 2]'(by omega) := by congr 1
        rw [heq] at h2; omega
  -- Internal disjointness: if `cs[t1]` and `cs[t2]` (`t1 < t2`) share an internal vertex,
  -- merge them into a single bridge `(cs[t1].a, cs[t2].b)` and shorten `cs`!
  have hdisj : ∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
      ∀ (j1 : ℕ), 0 < j1 → ∀ (hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
      ∀ (j2 : ℕ), 0 < j2 → ∀ (hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
      (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega) := by
    intro t1 t2 ht1 ht2 ht12 j1 hj1a hj1b j2 hj2a hj2b hmeet
    have ha_lt_b : (cs[t1]'ht1).a < (cs[t2]'ht2).b := by
      have hbi : ∀ d : ℕ, ∀ hd : t1 + d < cs.length, (cs[t1]'ht1).a < (cs[t1 + d]'hd).b := by
        intro d
        induction d with
        | zero => intro _; exact (cs[t1]'ht1).ha
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := (hmono (t1 + d) hd).2.2
          have heq : cs[t1 + (d + 1)]'hd = cs[t1 + d + 1]'hd := by congr 1
          rw [heq]; omega
      have := hbi (t2 - t1) (by omega)
      have hidx : t1 + (t2 - t1) = t2 := by omega
      simpa [hidx] using this
    obtain ⟨B, hBa, hBb⟩ := merge_intersecting_bridges hP.1 (cs[t1]'ht1) (cs[t2]'ht2) ha_lt_b hj1a hj1b hj2a hj2b hmeet
    let cs' := cs.take t1 ++ [B] ++ cs.drop (t2 + 1)
    have hcs'_len : cs'.length < cs.length := by
      simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
    have htl : (cs.take t1).length = t1 := by simp only [List.length_take]; omega
    have hcs'_pos : 0 < cs'.length := by
      simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
    have hvalid' : ValidBridgeChain r s cs' := by
      refine ⟨hcs'_pos, ?_, ?_, ?_⟩
      · by_cases ht10 : t1 = 0
        · have htk : cs.take t1 = [] := by simp [ht10]
          simp only [cs', htk, List.nil_append, List.singleton_append, List.getElem_cons_zero]
          rw [hBa]; simpa [ht10] using hstart
        · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htl]; omega),
              List.getElem_append_left (by omega : 0 < (cs.take t1).length)]
          simp only [List.getElem_take]; exact hstart
      · by_cases ht2e : t2 + 1 = cs.length
        · have hdr : cs.drop (t2 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [cs', hdr, List.append_nil]
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, htl]; omega)]
          have h0 : (cs.take t1 ++ [B]).length - 1 - (cs.take t1).length = 0 := by
            simp only [List.length_append, List.length_singleton, htl]; omega
          simp only [h0, List.getElem_singleton, hBb]
          have hidx : t2 = cs.length - 1 := by omega
          simpa [hidx] using hend
        · rw [List.getElem_append_right (by simp only [cs', List.length_append, List.length_singleton, List.length_drop, htl]; omega)]
          simp only [List.getElem_drop]
          convert hend using 2; congr 1
          simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
      · intro t ht
        have h1len : (cs.take t1 ++ [B]).length = t1 + 1 := by
          simp only [List.length_append, List.length_singleton, htl]
        have ht_lt : t + 1 < cs'.length := ht
        have hcs'_eq : cs'.length = t1 + 1 + (cs.length - (t2 + 1)) := by
          simp only [cs', List.length_append, List.length_take, List.length_singleton, List.length_drop]; omega
        by_cases h1 : t + 1 < t1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hov t (by omega)
        · by_cases h2 : t + 1 = t1
          · have hL : cs'[t + 1]'ht = B := by
              dsimp only [cs']
              rw [List.getElem_append_left (by omega : t + 1 < (cs.take t1 ++ [B]).length),
                  List.getElem_append_right (by omega : (cs.take t1).length ≤ t + 1)]
              have h0 : t + 1 - (cs.take t1).length = 0 := by omega
              simp only [h0, List.getElem_singleton]
            have hR : cs'[t]'(by omega) = cs[t]'(by omega) := by
              dsimp only [cs']
              rw [List.getElem_append_left (by omega : t < (cs.take t1 ++ [B]).length),
                  List.getElem_append_left (by omega : t < (cs.take t1).length)]
              simp only [List.getElem_take]
            rw [hL, hR, hBa]
            have hstep := hov t (by omega); convert hstep using 2; congr 1; omega
          · by_cases h3 : t = t1
            · have hL : cs'[t + 1]'ht = cs[t2 + 1]'(by omega) := by
                dsimp only [cs']
                rw [List.getElem_append_right (by omega : (cs.take t1 ++ [B]).length ≤ t + 1)]
                simp only [List.getElem_drop]; congr 1; omega
              have hR : cs'[t]'(by omega) = B := by
                dsimp only [cs']
                rw [List.getElem_append_left (by omega : t < (cs.take t1 ++ [B]).length),
                    List.getElem_append_right (by omega : (cs.take t1).length ≤ t)]
                have h0 : t - (cs.take t1).length = 0 := by omega
                simp only [h0, List.getElem_singleton]
              rw [hL, hR, hBb]
              exact hov t2 (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_drop]
              have hstep := hov (t2 + 1 + (t - (t1 + 1))) (by omega)
              convert hstep using 2 <;> (congr 1; omega)
    have := hmin cs' hvalid'; omega
  exact ⟨cs, hne, hstart, hend, hmono, fun t ht => hno_skip t (t + 2) ht (by omega),
         fun h2 => ⟨h1_ge_r h2, h2_le_s h2⟩, hdisj⟩

/-- **Two-Path Swap Induction (`cycle_of_bridge_chain`):**
    From a minimal internally-disjoint bridge chain `cs` spanning `[r, s]` (`0 < r ≤ s < P.length - 1`),
    `r' ∈ (cs[0].a, r]` with `H.Adj P[0] P[r']`, and `s' ∈ [s, cs.last.b)` with `H.Adj P[s'] P[p-1]`,
    constructs a simple cycle `C` containing every `P[i]` for `i ∈ [0, cs[0].a] ∪ [r', r] ∪ [s, s'] ∪ [cs.last.b, p-1]`! -/
lemma cycle_of_bridge_chain {W : Type} [DecidableEq W] {H : SimpleGraph W}
    {P : List W} (hP : IsSimplePath H P)
    {r s r' s' : ℕ} (_hr0 : 0 < r) (hrs : r ≤ s) (hsp : s + 1 < P.length)
    (cs : List (Bridge H P)) (hne : 0 < cs.length)
    (hstart : cs[0].a < r) (_hend : s < cs[cs.length - 1].b)
    (hmono : ∀ (t : ℕ) (ht : t + 1 < cs.length),
      cs[t].a < cs[t + 1].a ∧ cs[t + 1].a < cs[t].b ∧ cs[t].b < cs[t + 1].b)
    (hskip : ∀ (t : ℕ) (ht : t + 2 < cs.length), cs[t].b ≤ cs[t + 2].a)
    (h2bd : ∀ (h2 : 1 < cs.length), r ≤ cs[1].a ∧ cs[cs.length - 2].b ≤ s)
    (hdisj : ∀ (t1 t2 : ℕ) (ht1 : t1 < cs.length) (ht2 : t2 < cs.length), t1 < t2 →
      ∀ (j1 : ℕ), 0 < j1 → ∀ (_hj1 : j1 + 1 < (cs[t1]'ht1).path.length),
      ∀ (j2 : ℕ), 0 < j2 → ∀ (_hj2 : j2 + 1 < (cs[t2]'ht2).path.length),
      (cs[t1]'ht1).path[j1]'(by omega) ≠ (cs[t2]'ht2).path[j2]'(by omega))
    (hr'a : cs[0].a < r') (hr'r : r' ≤ r) (hadj_r' : H.Adj (P[0]'(by omega)) (P[r']'(by omega)))
    (hs's : s ≤ s') (hs'b : s' < cs[cs.length - 1].b)
    (hadj_s' : H.Adj (P[s']'(by have := (cs[cs.length - 1]'(by omega)).hb; omega)) (P[P.length - 1]'(by omega))) :
    ∃ C : List W, IsSimpleCycle H C ∧
      (∀ (i : ℕ) (hi : i < P.length),
        (i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r) ∨ (s ≤ i ∧ i ≤ s') ∨ cs[cs.length - 1].b ≤ i) →
        P[i]'hi ∈ C) := by
  -- Helper: target endpoint for the lower path after processing bridges `0..t` (`t < cs.length`)
  let target (t : ℕ) : ℕ :=
    if ht : t + 1 < cs.length then (cs[t + 1]'ht).a else s'
  have htarget_lt : ∀ (t : ℕ) (ht : t < cs.length), target t < (cs[t]'ht).b := by
    intro t ht
    dsimp only [target]
    split_ifs with h1
    · exact (hmono t h1).2.1
    · have heq : t = cs.length - 1 := by omega
      have hB : cs[t]'ht = cs[cs.length - 1]'(by omega) := by congr 1
      rw [hB]; exact hs'b
  have htarget_ge_r' : r' ≤ target 0 := by
    dsimp only [target]
    split_ifs with h1
    · have h1' : r ≤ (cs[0 + 1]'h1).a := by simpa using (h2bd h1).1
      omega
    · omega
  have htarget_step : ∀ (t : ℕ) (ht : t + 1 < cs.length), (cs[t]'(by omega)).b ≤ target (t + 1) := by
    intro t ht
    dsimp only [target]
    split_ifs with h2
    · exact hskip t h2
    · have hlen2 : 1 < cs.length := by omega
      have hle := (h2bd hlen2).2
      have hB : cs[t]'(by omega) = cs[cs.length - 2]'(by omega) := by congr 1; omega
      rw [hB]; omega
  -- Helper: a vertex `x` is "used by bridges `0..t` or `P[0..bound]`"
  let InUsed (t : ℕ) (bound : ℕ) (x : W) : Prop :=
    (∃ i ≤ bound, ∃ hi : i < P.length, P[i]'hi = x) ∨
    (∃ u ≤ t, ∃ hu : u < cs.length, ∃ j : ℕ, 0 < j ∧ ∃ hj : j + 1 < (cs[u]'hu).path.length,
      (cs[u]'hu).path[j]'(by omega) = x)
  -- Helper: `P[idx]` (`idx > bound`) is NOT in `InUsed t bound`!
  have hP_not_inUsed : ∀ (t bound idx : ℕ) (hidx : idx < P.length), bound < idx →
      ¬ InUsed t bound (P[idx]'hidx) := by
    intro t bound idx hidx hgt hmem
    rcases hmem with ⟨i, hi_le, hi_lt, heq⟩ | ⟨u, _, hu, j, hj1, hj2, heq⟩
    · have hfin : (⟨i, hi_lt⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
        List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    · exact (cs[u]'hu).hint j hj1 hj2 (heq ▸ List.getElem_mem _)
  -- Helper: an internal vertex of bridge `t+1` is NOT in `InUsed t bound`!
  have hB_not_inUsed : ∀ (t bound : ℕ) (ht1 : t + 1 < cs.length)
      (j : ℕ) (hj1 : 0 < j) (hj2 : j + 1 < (cs[t + 1]'ht1).path.length),
      ¬ InUsed t bound ((cs[t + 1]'ht1).path[j]'(by omega)) := by
    intro t bound ht1 j hj1 hj2 hmem
    rcases hmem with ⟨i, _, hi_lt, heq⟩ | ⟨u, hu_le, hu, j0, hj0a, hj0b, heq⟩
    · exact (cs[t + 1]'ht1).hint j hj1 hj2 (heq ▸ List.getElem_mem _)
    · exact hdisj u (t + 1) hu ht1 (by omega) j0 hj0a hj0b j hj1 hj2 heq
  -- Inductive invariant for `0 ≤ t < cs.length`:
  -- Two simple paths `U, L` starting at `P[0]`, sharing ONLY `P[0]`,
  -- `U` ends at `P[cs[t].b]`, `L` ends at `P[target t]`,
  -- all vertices of `U` and `L` lie in `InUsed t cs[t].b`,
  -- and every `P[i]` with `i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r)` lies in `U` or `L`
  -- (and if `t = cs.length - 1`, also every `P[i]` with `s ≤ i ∧ i ≤ s'` lies in `U` or `L`!).
  have hind : ∀ (t : ℕ) (ht : t < cs.length),
      ∃ U L : List W,
        IsSimplePath H U ∧ IsSimplePath H L ∧
        ∃ hUlen : 2 ≤ U.length, ∃ hLlen : 2 ≤ L.length,
        U[0]'(by omega) = P[0]'(by omega) ∧ L[0]'(by omega) = P[0]'(by omega) ∧
        U[U.length - 1]'(by omega) = P[(cs[t]'ht).b]'(cs[t]'ht).hb ∧
        L[L.length - 1]'(by omega) = P[target t]'(by have := htarget_lt t ht; have := (cs[t]'ht).hb; omega) ∧
        (∀ x ∈ U, ∀ (j : ℕ), 0 < j → ∀ (_hj : j < L.length), L[j]'(by omega) ≠ x) ∧
        (∀ x ∈ U, InUsed t (cs[t]'ht).b x) ∧
        (∀ x ∈ L, InUsed t (cs[t]'ht).b x) ∧
        (∀ (i : ℕ) (hi : i < P.length), (i ≤ cs[0].a ∨ (r' ≤ i ∧ i ≤ r)) → P[i]'hi ∈ U ∨ P[i]'hi ∈ L) ∧
        (t = cs.length - 1 → ∀ (i : ℕ) (hi : i < P.length), s ≤ i → i ≤ s' → P[i]'hi ∈ U ∨ P[i]'hi ∈ L) := by
    intro t
    induction t with
    | zero =>
      intro ht0
      -- Base case t = 0:
      -- U = sliceFwd P 0 cs[0].a ++ cs[0].path.tail
      -- L = P[0] :: sliceFwd P r' (target 0)
      let B0 := cs[0]'ht0
      have hB0_a : B0.a = cs[0].a := rfl
      have hB0_b : B0.b = cs[0].b := rfl
      have hB0_plen : B0.path.length = (cs[0]'ht0).path.length := rfl
      have hB0a_lt : B0.a < P.length := by have := B0.ha; have := B0.hb; omega
      let U1 := sliceFwd P 0 B0.a
      let U := U1 ++ B0.path.tail
      have hU1p := sliceFwd_isSimplePath hP (a := 0) (b := B0.a) (by omega) hB0a_lt
      have hU1len : U1.length = B0.a + 1 := sliceFwd_length (by omega) hB0a_lt
      have hU1ne : U1 ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
      have hB0ne : B0.path ≠ [] := by intro h; have := B0.hlen; rw [h] at this; simp at this
      have hU_join : U1.getLast hU1ne = B0.path.head hB0ne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, sliceFwd_getElem (by omega) hB0a_lt]
        have hidx : 0 + (U1.length - 1) = B0.a := by omega
        simpa [hidx] using B0.hstart.symm
      have hU_disj : ∀ x ∈ U1, x ∈ B0.path.tail → False := by
        intro x hx1 hx2
        obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hx1
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hx2
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        by_cases hjend : j + 1 = B0.path.length - 1
        · have hEq : P[B0.b]'B0.hb = P[i]'hiP := by
            rw [← B0.hend, ← hjeq]; congr 1; omega
          have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨i, hiP⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; have := B0.ha; omega
        · exact B0.hint (j + 1) (by omega) (by omega) (hjeq.symm ▸ (List.getElem_mem hiP : P[i]'hiP ∈ P))
      have hUp : IsSimplePath H U := isSimplePath_append_tail hU1p B0.hpath hU1ne hB0ne hU_join hU_disj
      have hUlen : 2 ≤ U.length := by
        have := @List.length_tail W B0.path; have := B0.hlen
        simp only [U, List.length_append]; omega
      -- Build L = P[0] :: sliceFwd P r' (target 0)
      have ht0_lt : target 0 < P.length := by have := htarget_lt 0 ht0; have := B0.hb; omega
      let Ltail := sliceFwd P r' (target 0)
      let L := (P[0]'(by omega)) :: Ltail
      have hLtailp := sliceFwd_isSimplePath hP htarget_ge_r' ht0_lt
      have hLtaillen : Ltail.length = target 0 - r' + 1 := sliceFwd_length htarget_ge_r' ht0_lt
      have h0notL : P[0]'(by omega) ∉ Ltail := by
        intro hmem
        obtain ⟨i, hir', _, hiP, heq⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hmem
        have hfin : (⟨i, hiP⟩ : Fin P.length) = ⟨0, by omega⟩ :=
          List.nodup_iff_injective_get.mp hP.1 heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hLp : IsSimplePath H L := by
        refine ⟨List.nodup_cons.mpr ⟨h0notL, hLtailp.1⟩, ?_⟩
        rw [isChain_iff_get]
        intro i hi
        cases i with
        | zero =>
          simp only [L, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [sliceFwd_getElem htarget_ge_r' ht0_lt]; simpa using hadj_r'
        | succ j =>
          simp only [L, List.getElem_cons_succ]
          exact (isChain_iff_get Ltail).mp hLtailp.2 j (by simp only [L, List.length_cons] at hi; omega)
      have hLlen : 2 ≤ L.length := by simp only [L, List.length_cons]; omega
      refine ⟨U, L, hUp, hLp, hUlen, hLlen, ?_, by simp [L], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [U, List.getElem_append_left (by omega : 0 < U1.length)]
        rw [sliceFwd_getElem (by omega) hB0a_lt]
      · have htl_pos : 0 < B0.path.tail.length := by have := @List.length_tail W B0.path; have := B0.hlen; omega
        simp only [U]
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        simp only [List.getElem_tail]
        have hidx : (U1 ++ B0.path.tail).length - 1 - U1.length + 1 = B0.path.length - 1 := by
          rw [List.length_append, List.length_tail]; have := B0.hlen; omega
        have h1 : B0.path[(U1 ++ B0.path.tail).length - 1 - U1.length + 1]'(by omega) = B0.path[B0.path.length - 1]'(by omega) := by congr 1
        rw [h1, B0.hend]
      · simp only [L, List.length_cons, Nat.add_sub_cancel]
        have hget : ((P[0]'(by omega)) :: Ltail)[Ltail.length]'(by simp) = Ltail[Ltail.length - 1]'(by omega) := by
          rw [← List.getElem_cons_succ (a := P[0]'(by omega)) (as := Ltail) (i := Ltail.length - 1) (h := by simp; omega)]
          congr 1; omega
        rw [hget, sliceFwd_getElem htarget_ge_r' ht0_lt]
        congr 1; omega
      · -- Disjointness of U and L.tail (= Ltail)
        intro x hxU j hj1 hj2 heq
        have hxLtail : x ∈ Ltail := by
          rw [← heq]
          cases j with
          | zero => omega
          | succ m => simp only [L, List.getElem_cons_succ]; exact List.getElem_mem _
        obtain ⟨iL, hiLr', hiLt, hiLP, rfl⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hxLtail
        rcases List.mem_append.mp hxU with hxU1 | hxB
        · obtain ⟨iU, _, hiUa, hiUP, hEq⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hxU1
          have hfin : (⟨iU, hiUP⟩ : Fin P.length) = ⟨iL, hiLP⟩ :=
            List.nodup_iff_injective_get.mp hP.1 hEq
          have := congrArg Fin.val hfin; dsimp at this; omega
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B0.path.length - 1
          · have hEq : P[B0.b]'B0.hb = P[iL]'hiLP := by rw [← B0.hend, ← hkeq]; congr 1; omega
            have hfin : (⟨B0.b, B0.hb⟩ : Fin P.length) = ⟨iL, hiLP⟩ :=
              List.nodup_iff_injective_get.mp hP.1 hEq
            have := congrArg Fin.val hfin; dsimp at this; have := htarget_lt 0 ht0; omega
          · exact B0.hint (k + 1) (by omega) (by omega) (hkeq.symm ▸ (List.getElem_mem hiLP : P[iL]'hiLP ∈ P))
      · -- All vertices of U lie in InUsed 0 B0.b
        intro x hxU
        rcases List.mem_append.mp hxU with hxU1 | hxB
        · obtain ⟨i, _, hia, hiP, rfl⟩ := (mem_sliceFwd_iff (by omega) hB0a_lt).mp hxU1
          left; exact ⟨i, by have := B0.ha; omega, hiP, rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B0.path.length - 1
          · left; refine ⟨B0.b, le_refl _, B0.hb, ?_⟩
            rw [← B0.hend, ← hkeq]; congr 1; omega
          · right; exact ⟨0, le_refl _, ht0, k + 1, by omega, by omega, hkeq⟩
      · -- All vertices of L lie in InUsed 0 B0.b
        intro x hxL
        rcases List.mem_cons.mp hxL with rfl | hxLt
        · left; exact ⟨0, by omega, by omega, rfl⟩
        · obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mp hxLt
          left; exact ⟨i, by have := htarget_lt 0 ht0; omega, hiP, rfl⟩
      · -- Coverage of `[0, cs[0].a] ∪ [r', r]`
        intro i hi hcond
        rcases hcond with hle | ⟨hr'i, hir⟩
        · left; apply List.mem_append_left
          exact (mem_sliceFwd_iff (by omega) hB0a_lt).mpr ⟨i, by omega, hle, hi, rfl⟩
        · right; apply List.mem_cons_of_mem
          exact (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mpr ⟨i, hr'i, by
            dsimp only [target]; split_ifs with h1
            · have h1' : r ≤ (cs[0 + 1]'h1).a := by simpa using (h2bd h1).1
              omega
            · omega, hi, rfl⟩
      · -- Coverage of `[s, s']` when `0 = cs.length - 1` (i.e. `cs.length = 1`)
        intro hlen1 i hi hsi his'
        right; apply List.mem_cons_of_mem
        have ht0_eq : target 0 = s' := by
          dsimp only [target]; rw [dif_neg (by omega)]
        exact (mem_sliceFwd_iff htarget_ge_r' ht0_lt).mpr ⟨i, by omega, by omega, hi, rfl⟩
    | succ t ih =>
      intro ht1
      obtain ⟨U, L, hUp, hLp, hUlen, hLlen, hU0, hL0, hUend, hLend, hULdisj, hUused, hLused, hcov1, _⟩ :=
        ih (by omega)
      -- Swap step!
      -- U' = L ++ cs[t+1].path.tail  (starts at P[0], ends at P[cs[t+1].b])
      -- L' = U ++ (sliceFwd P cs[t].b (target (t+1))).tail  (starts at P[0], ends at P[target (t+1)])
      let Bt := cs[t]'(by omega)
      let B1 := cs[t + 1]'ht1
      have hBt_b : Bt.b = (cs[t]'(by omega)).b := rfl
      have hB1_a : B1.a = (cs[t + 1]'ht1).a := rfl
      have hB1_b : B1.b = (cs[t + 1]'ht1).b := rfl
      have hB1_plen : B1.path.length = (cs[t + 1]'ht1).path.length := rfl
      have hBt_lt_B1 : Bt.b < B1.b := (hmono t ht1).2.2
      have htarget_t_eq : target t = B1.a := by dsimp only [target]; rw [dif_pos ht1]
      have hBt_le_targ1 : Bt.b ≤ target (t + 1) := htarget_step t ht1
      have htarg1_lt_B1 : target (t + 1) < B1.b := htarget_lt (t + 1) ht1
      have htarg1_lt_P : target (t + 1) < P.length := by have := B1.hb; omega
      let U' := L ++ B1.path.tail
      let seg := sliceFwd P Bt.b (target (t + 1))
      let L' := U ++ seg.tail
      have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen
      have hUne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen
      have hB1ne : B1.path ≠ [] := by intro h; have := B1.hlen; rw [h] at this; simp at this
      have hsegp := sliceFwd_isSimplePath hP hBt_le_targ1 htarg1_lt_P
      have hseglen : seg.length = target (t + 1) - Bt.b + 1 := sliceFwd_length hBt_le_targ1 htarg1_lt_P
      have hsegne : seg ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
      -- Verify U' is a simple path
      have hU'_join : L.getLast hLne = B1.path.head hB1ne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hLend, B1.hstart]
        congr 1
      have hU'_disj : ∀ x ∈ L, x ∈ B1.path.tail → False := by
        intro x hxL hxB
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxB
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        by_cases hjend : j + 1 = B1.path.length - 1
        · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hjeq, ← B1.hend]; congr 1
          exact hP_not_inUsed t Bt.b B1.b B1.hb hBt_lt_B1 (hx_eq ▸ hLused x hxL)
        · exact hB_not_inUsed t Bt.b ht1 (j + 1) (by omega) (by omega) (hjeq ▸ hLused x hxL)
      have hU'p : IsSimplePath H U' := isSimplePath_append_tail hLp B1.hpath hLne hB1ne hU'_join hU'_disj
      -- Verify L' is a simple path
      have hL'_join : U.getLast hUne = seg.head hsegne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hUend, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
        simp [hBt_b]
      have hL'_disj : ∀ x ∈ U, x ∈ seg.tail → False := by
        intro x hxU hxS
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxS
        simp only [List.getElem_tail, List.length_tail] at hj hjeq
        rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hjeq
        exact hP_not_inUsed t Bt.b (Bt.b + (j + 1)) (by omega) (by omega) (hjeq ▸ hUused x hxU)
      have hL'p : IsSimplePath H L' := isSimplePath_append_tail hUp hsegp hUne hsegne hL'_join hL'_disj
      have hU'len : 2 ≤ U'.length := by simp only [U', List.length_append]; omega
      have hL'len : 2 ≤ L'.length := by simp only [L', List.length_append]; omega
      refine ⟨U', L', hU'p, hL'p, hU'len, hL'len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [U', List.getElem_append_left (by omega : 0 < L.length)]; exact hL0
      · simp only [L', List.getElem_append_left (by omega : 0 < U.length)]; exact hU0
      · have htpos : 0 < B1.path.tail.length := by have := @List.length_tail W B1.path; have := B1.hlen; omega
        simp only [U']
        rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        simp only [List.getElem_tail]
        have hidx : (L ++ B1.path.tail).length - 1 - L.length + 1 = B1.path.length - 1 := by
          rw [List.length_append, List.length_tail]; have := B1.hlen; omega
        have h1 : B1.path[(L ++ B1.path.tail).length - 1 - L.length + 1]'(by omega) = B1.path[B1.path.length - 1]'(by omega) := by congr 1
        rw [h1, B1.hend]
      · by_cases hseg1 : seg.tail.length = 0
        · have hseg_nil : seg.tail = [] := List.eq_nil_of_length_eq_zero hseg1
          have heq_tb : Bt.b = target (t + 1) := by have := @List.length_tail W seg; omega
          simp only [L', hseg_nil, List.append_nil]
          rw [hUend]; congr 1
        · have htpos : 0 < seg.tail.length := Nat.pos_of_ne_zero hseg1
          have htpos' : 0 < target (t + 1) - Bt.b := by rw [List.length_tail, hseglen] at htpos; omega
          simp only [L']
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          simp only [List.getElem_tail]
          rw [sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]
          congr 1; rw [List.length_append, List.length_tail, hseglen]; omega
      · -- Disjointness of U' = L ++ B1.path.tail and L'.tail
        intro x hxU' j hj1 hj2 hjeq
        by_cases hjU : j < U.length
        · have hxU : L'[j]'(by omega) = U[j]'hjU := List.getElem_append_left hjU
          rw [hxU] at hjeq
          rcases List.mem_append.mp hxU' with hxL | hxB1
          · -- x ∈ L and x = U[j] (j > 0): impossible since U and L share only P[0]!
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxL
            by_cases hk0 : k = 0
            · have hx0 : x = P[0]'(by omega) := by rw [← hkeq, ← hL0]; congr 1
              have hU0' : U[j]'hjU = U[0]'(by omega) := by rw [hjeq, hx0, hU0]
              have hfin : (⟨j, hjU⟩ : Fin U.length) = ⟨0, by omega⟩ :=
                List.nodup_iff_injective_get.mp hUp.1 hU0'
              have := congrArg Fin.val hfin; dsimp at this; omega
            · exact hULdisj x (hjeq ▸ List.getElem_mem _) k (by omega) hk hkeq
          · -- x ∈ B1.path.tail and x ∈ U (⊆ InUsed t Bt.b): impossible!
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
            simp only [List.getElem_tail, List.length_tail] at hk hkeq
            have hxU_mem : x ∈ U := hjeq ▸ List.getElem_mem _
            by_cases hkend : k + 1 = B1.path.length - 1
            · have hx_eq : x = P[B1.b]'B1.hb := by rw [← hkeq, ← B1.hend]; congr 1
              exact hP_not_inUsed t Bt.b B1.b B1.hb hBt_lt_B1 (hx_eq ▸ hUused x hxU_mem)
            · exact hB_not_inUsed t Bt.b ht1 (k + 1) (by omega) (by omega) (hkeq ▸ hUused x hxU_mem)
        · -- L'[j] ∈ seg.tail: it is P[idx] with Bt.b < idx ≤ target (t+1) < B1.b!
          have hxseg : L'[j]'(by omega) = seg.tail[j - U.length]'(by simp only [L', List.length_append] at hj2; omega) :=
            List.getElem_append_right (by omega)
          rw [hxseg, List.getElem_tail, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P] at hjeq
          have hidx_gt : Bt.b < Bt.b + (j - U.length + 1) := by omega
          have hidx_le : Bt.b + (j - U.length + 1) ≤ target (t + 1) := by
            simp only [L', List.length_append, List.length_tail] at hj2; omega
          rcases List.mem_append.mp hxU' with hxL | hxB1
          · exact hP_not_inUsed t Bt.b (Bt.b + (j - U.length + 1)) (by omega) hidx_gt (hjeq ▸ hLused x hxL)
          · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
            simp only [List.getElem_tail, List.length_tail] at hk hkeq
            by_cases hkend : k + 1 = B1.path.length - 1
            · have hEq : P[B1.b]'B1.hb = P[Bt.b + (j - U.length + 1)]'(by omega) := by
                rw [← B1.hend, hjeq, ← hkeq]; congr 1; omega
              have hfin : (⟨B1.b, B1.hb⟩ : Fin P.length) = ⟨Bt.b + (j - U.length + 1), by omega⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hEq
              have := congrArg Fin.val hfin; dsimp at this; omega
            · exact B1.hint (k + 1) (by omega) (by omega) (hkeq.symm ▸ hjeq.symm ▸ (List.getElem_mem (by omega) : P[Bt.b + (j - U.length + 1)]'(by omega) ∈ P))
      · -- InUsed for U'
        intro x hxU'
        rcases List.mem_append.mp hxU' with hxL | hxB1
        · rcases hLused x hxL with ⟨i, hi_le, hiP, rfl⟩ | ⟨u, hu_le, hu, j, hj1, hj2, rfl⟩
          · left; exact ⟨i, by omega, hiP, rfl⟩
          · right; exact ⟨u, by omega, hu, j, hj1, hj2, rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxB1
          simp only [List.getElem_tail, List.length_tail] at hk hkeq
          by_cases hkend : k + 1 = B1.path.length - 1
          · left; refine ⟨B1.b, le_refl _, B1.hb, ?_⟩; rw [← B1.hend, ← hkeq]; congr 1; omega
          · right; exact ⟨t + 1, le_refl _, ht1, k + 1, by omega, by omega, hkeq⟩
      · -- InUsed for L'
        intro x hxL'
        rcases List.mem_append.mp hxL' with hxU | hxS
        · rcases hUused x hxU with ⟨i, hi_le, hiP, rfl⟩ | ⟨u, hu_le, hu, j, hj1, hj2, rfl⟩
          · left; exact ⟨i, by omega, hiP, rfl⟩
          · right; exact ⟨u, by omega, hu, j, hj1, hj2, rfl⟩
        · have hxS' : x ∈ seg := List.mem_of_mem_tail hxS
          obtain ⟨i, _, hit, hiP, rfl⟩ := (mem_sliceFwd_iff hBt_le_targ1 htarg1_lt_P).mp hxS'
          left; exact ⟨i, by omega, hiP, rfl⟩
      · -- Coverage of `[0, cs[0].a] ∪ [r', r]`
        intro i hi hcond
        rcases hcov1 i hi hcond with hU | hL
        · right; exact List.mem_append_left _ hU
        · left; exact List.mem_append_left _ hL
      · -- Coverage of `[s, s']` when `t + 1 = cs.length - 1`
        intro hlast i hi hsi his'
        right
        have htarg_eq : target (t + 1) = s' := by dsimp only [target]; rw [dif_neg (by omega)]
        have hBt_le_s : Bt.b ≤ s := by
          have hle := (h2bd (by omega)).2
          have hB : cs[t]'(by omega) = cs[cs.length - 2]'(by omega) := by congr 1; omega
          simpa [Bt, hB] using hle
        by_cases heqb : i = Bt.b
        · apply List.mem_append_left
          have hEq : P[i]'hi = U[U.length - 1]'(by omega) := by rw [hUend]; congr 1
          rw [hEq]; exact List.getElem_mem _
        · apply List.mem_append_right
          have hj_lt : i - Bt.b - 1 < seg.tail.length := by rw [List.length_tail]; omega
          have hget : seg.tail[i - Bt.b - 1]'hj_lt = P[i]'hi := by
            rw [List.getElem_tail, sliceFwd_getElem hBt_le_targ1 htarg1_lt_P]; congr 1; omega
          rw [← hget]; exact List.getElem_mem _
  -- Close at `t = cs.length - 1`!
  obtain ⟨U, L, hUp, hLp, hUlen, hLlen, hU0, hL0, hUend, hLend, hULdisj, hUused, hLused, hcov1, hcov2⟩ :=
    hind (cs.length - 1) (by omega)
  let Bk := cs[cs.length - 1]'(by omega)
  have hBk_b : Bk.b = (cs[cs.length - 1]'(by omega)).b := rfl
  have hBk_hb : Bk.b < P.length := Bk.hb
  have htarg_last : target (cs.length - 1) = s' := by dsimp only [target]; rw [dif_neg (by omega)]
  have hLend' : L[L.length - 1]'(by omega) = P[s']'(by omega) := by simpa [htarg_last] using hLend
  -- Extend U along `P[Bk.b .. P.length - 1]` to get Ufin, and L by edge `P[s'] ~ P[P.length - 1]` to get Lfin!
  let tailP := sliceFwd P Bk.b (P.length - 1)
  have htailPp := sliceFwd_isSimplePath hP (a := Bk.b) (b := P.length - 1) (by omega) (by omega)
  have htailPlen : tailP.length = P.length - 1 - Bk.b + 1 := sliceFwd_length (by omega) (by omega)
  have htailP_tlen : tailP.tail.length = P.length - 1 - Bk.b := by rw [List.length_tail, htailPlen]; omega
  have htailPne : tailP ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_nil] at this; omega
  have hUne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen
  have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen
  let Ufin := U ++ tailP.tail
  let Lfin := L ++ [P[P.length - 1]'(by omega)]
  have hUfin_p : IsSimplePath H Ufin := by
    apply isSimplePath_append_tail hUp htailPp hUne htailPne
    · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, hUend,
          sliceFwd_getElem (by omega) (by omega)]; simp [hBk_b]
    · intro x hxU hxT
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxT
      have hj_le : j < P.length - 1 - Bk.b := by
        change j < tailP.tail.length at hj; omega
      simp only [List.getElem_tail] at hjeq
      rw [sliceFwd_getElem (by omega) (by omega)] at hjeq
      exact hP_not_inUsed (cs.length - 1) Bk.b (Bk.b + (j + 1)) (by omega) (by omega) (hjeq ▸ hUused x hxU)
  have hLfin_p : IsSimplePath H Lfin := by
    have hlast_not_L : P[P.length - 1]'(by omega) ∉ L := by
      intro hmem
      by_cases hBk_end : Bk.b = P.length - 1
      · have hEq : P[P.length - 1]'(by omega) = U[U.length - 1]'(by omega) := by rw [hUend]; congr 1; omega
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
        by_cases hk0 : k = 0
        · have h0eq : P[0]'(by omega) = P[P.length - 1]'(by omega) := by rw [← hL0, ← hkeq]; congr 1; omega
          have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩ :=
            List.nodup_iff_injective_get.mp hP.1 h0eq
          have := congrArg Fin.val hfin; dsimp at this; omega
        · exact hULdisj (P[P.length - 1]'(by omega)) (hEq.symm ▸ (List.getElem_mem (by omega) : U[U.length - 1]'(by omega) ∈ U)) k (by omega) hk hkeq
      · exact hP_not_inUsed (cs.length - 1) Bk.b (P.length - 1) (by omega) (by have := Bk.hb; omega) (hLused _ hmem)
    refine ⟨List.nodup_append.mpr ⟨hLp.1, List.nodup_singleton _, fun x hx y hy hxy => hlast_not_L (by
      rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, ?_⟩
    rw [isChain_iff_get]
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (isChain_iff_get L).mp hLp.2 i hlt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : i + 1 - L.length = 0 := by omega
      have hli : L[i]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      simp only [h0, List.getElem_singleton, hli, hLend']; exact hadj_s'
  have hUfin_end : Ufin[Ufin.length - 1]'(by simp only [Ufin, List.length_append]; omega) = P[P.length - 1]'(by omega) := by
    by_cases htp0 : tailP.tail.length = 0
    · have htnil : tailP.tail = [] := List.eq_nil_of_length_eq_zero htp0
      have hBkeq : Bk.b = P.length - 1 := by have := @List.length_tail W tailP; have := Bk.hb; omega
      simp only [Ufin, htnil, List.append_nil]
      rw [hUend]; congr 1
    · have htpos : 0 < tailP.tail.length := Nat.pos_of_ne_zero htp0
      simp only [Ufin]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      simp only [List.getElem_tail]
      rw [sliceFwd_getElem (by have := Bk.hb; omega) (by omega)]
      congr 1; rw [List.length_append, List.length_tail, htailPlen]; have := Bk.hb; omega
  have hLfin_end : Lfin[Lfin.length - 1]'(by simp only [Lfin, List.length_append, List.length_singleton]; omega) = P[P.length - 1]'(by omega) := by
    simp only [Lfin, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (le_refl _)]; simp
  have hC := isSimpleCycle_of_two_paths hUfin_p hLfin_p
    (by simp only [Ufin, List.length_append]; omega)
    (by simp only [Lfin, List.length_append, List.length_singleton]; omega)
    (by simp only [Ufin, Lfin, List.length_append, List.length_singleton]; omega)
    (by simp only [Ufin, Lfin, List.getElem_append_left (by omega : 0 < U.length),
          List.getElem_append_left (by omega : 0 < L.length)]; rw [hU0, hL0])
    (by rw [hUfin_end, hLfin_end])
    (by
      intro x hxUfin j hj1 hj2 hjeq
      have hjL : j < L.length := by simp only [Lfin, List.length_append, List.length_singleton] at hj2; omega
      rw [show Lfin[j]'(by omega) = L[j]'hjL from List.getElem_append_left hjL] at hjeq
      rcases List.mem_append.mp hxUfin with hxU | hxT
      · exact hULdisj x hxU j hj1 hjL hjeq
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxT
        simp only [List.getElem_tail, List.length_tail] at hk hkeq
        rw [sliceFwd_getElem (by have := Bk.hb; omega) (by omega)] at hkeq
        exact hP_not_inUsed (cs.length - 1) Bk.b (Bk.b + (k + 1)) (by omega) (by omega)
          (hkeq ▸ hjeq ▸ hLused (L[j]'hjL) (List.getElem_mem _)))
  refine ⟨Ufin ++ (Lfin.reverse.tail.take (Lfin.length - 2)), hC, ?_⟩
  -- Helper: any vertex in U or L belongs to the cycle!
  have hmem_of_U_or_L : ∀ x : W, (x ∈ U ∨ x ∈ L) → x ∈ Ufin ++ (Lfin.reverse.tail.take (Lfin.length - 2)) := by
    intro x hx
    rcases hx with hxU | hxL
    · exact List.mem_append_left _ (List.mem_append_left _ hxU)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxL
      by_cases hj0 : j = 0
      · apply List.mem_append_left; apply List.mem_append_left
        have hEq : L[j]'hj = U[0]'(by omega) := by rw [hU0, ← hL0]; congr 1
        rw [hEq]; exact List.getElem_mem _
      · apply List.mem_append_right
        have hk_lt : L.length - 1 - j < (Lfin.reverse.tail.take (Lfin.length - 2)).length := by
          simp only [Lfin, List.length_take, List.length_tail, List.length_reverse,
            List.length_append, List.length_singleton]; omega
        have hget : (Lfin.reverse.tail.take (Lfin.length - 2))[L.length - 1 - j]'hk_lt = L[j]'hj := by
          simp only [List.getElem_take, List.getElem_tail, List.getElem_reverse]
          have hidx : Lfin.length - 1 - (L.length - 1 - j + 1) = j := by
            simp only [Lfin, List.length_append, List.length_singleton]; omega
          rw [show Lfin[Lfin.length - 1 - (L.length - 1 - j + 1)]'(by omega) = Lfin[j]'(by
            simp only [Lfin, List.length_append, List.length_singleton]; omega) from by congr 1]
          exact List.getElem_append_left hj
        rw [← hget]; exact List.getElem_mem _
  intro i hi hcond
  rcases hcond with h1 | h2 | h3 | h4
  · exact hmem_of_U_or_L _ (hcov1 i hi (Or.inl h1))
  · exact hmem_of_U_or_L _ (hcov1 i hi (Or.inr h2))
  · exact hmem_of_U_or_L _ (hcov2 rfl i hi h3.1 h3.2)
  · apply List.mem_append_left
    by_cases heq : i = Bk.b
    · apply List.mem_append_left
      have hEq : P[i]'hi = U[U.length - 1]'(by omega) := by rw [hUend]; congr 1
      rw [hEq]; exact List.getElem_mem _
    · apply List.mem_append_right
      have hBk_lt : Bk.b < i := by omega
      have hj_lt : i - Bk.b - 1 < tailP.tail.length := by rw [List.length_tail, htailPlen]; omega
      have hget : tailP.tail[i - Bk.b - 1]'hj_lt = P[i]'hi := by
        rw [List.getElem_tail, sliceFwd_getElem (by have := Bk.hb; omega) (by omega)]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hj_lt

/-- A path with endpoint degree sum at least k yields a cycle on at least
min(k, path order) vertices. -/
theorem path_lemma_k {k : ℕ} {W : Type} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    (hl : 3 ≤ P.length) (hk : 3 ≤ k)
    (hd : k ≤ deg H P.toFinset (P[0]'(by omega)) +
      deg H P.toFinset (P[P.length-1]'(by omega))) :
    ∃ C : List W, IsSimpleCycle H C ∧ min k P.length ≤ C.length := by
  classical
  have hp_pos : 0 < P.length := by omega
  -- Index sets `I0 = {i ∈ [1..p-1] | P[0] ~ P[i]}`, `Il = {i ∈ [0..p-2] | P[i] ~ P[p-1]}`
  let N0idx : Finset ℕ := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, H.Adj (P[0]'hp_pos) (P[i]'hi))
  let Nlidx : Finset ℕ := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hN0_card : N0idx.card = deg H P.toFinset (P[0]'hp_pos) := by
    unfold deg
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj⟩
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      obtain ⟨hw,hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hadj⟩, rfl⟩
  have hNl_card : Nlidx.card = deg H P.toFinset (P[P.length - 1]'(by omega)) := by
    unfold deg
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), hadj.symm⟩
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
      have hfin : (⟨i1, h1⟩ : Fin P.length) = ⟨i2, h2⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      exact congrArg Fin.val hfin
    · intro w hw
      obtain ⟨hw,hadj⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hadj.symm⟩, rfl⟩
  have hN0pos : 0 < N0idx.card := Finset.card_pos.mpr ⟨1,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
      (isChain_iff_get P).mp hP.2 0 (by omega)⟩⟩
  have hNlpos : 0 < Nlidx.card := by
    refine Finset.card_pos.mpr ⟨P.length - 2, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
    have h := (isChain_iff_get P).mp hP.2 (P.length - 2) (by omega)
    simpa only [show P.length - 2 + 1 = P.length - 1 by omega] using h
  have h0_not_N0 : 0 ∉ N0idx := by
    intro h; obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp h; exact H.loopless.irrefl _ hadj
  have hl_not_Nl : P.length - 1 ∉ Nlidx := by
    intro h; obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp h; exact H.loopless.irrefl _ hadj
  -- Helper: build a cycle `P[0..j] ++ (P[i..p-1]).reverse` when `j < i`, `i - j + 2 ≤ P.length`,
  -- `P[j] ~ P[p-1]`, `P[0] ~ P[i]`, with ALL vertices in `P`!
  have hbuild_cross_cycle : ∀ (j i : ℕ) (_hji : j < i) (hi : i < P.length),
      i - j + 2 ≤ P.length →
      H.Adj (P[j]'(by omega)) (P[P.length - 1]'(by omega)) →
      H.Adj (P[0]'hp_pos) (P[i]'hi) →
      ∃ C : List W, IsSimpleCycle H C ∧ C.length = P.length - (i - j) + 1 ∧ ∀ x ∈ C, x ∈ P := by
    intro j i hji hi hge3 hadjJ hadjI
    let A := sliceFwd P 0 j
    let B := (sliceFwd P i (P.length - 1)).reverse
    have hAp := sliceFwd_isSimplePath hP (a := 0) (b := j) (by omega) (by omega)
    have hBp := isSimplePath_reverse (sliceFwd_isSimplePath hP (a := i) (b := P.length - 1) (by omega) (by omega))
    have hAlen : A.length = j + 1 := sliceFwd_length (by omega) (by omega)
    have hBlen : B.length = P.length - i := by rw [List.length_reverse, sliceFwd_length (by omega) (by omega)]; omega
    have hABdisj : ∀ x ∈ A, x ∉ B := by
      intro x hxA hxB
      obtain ⟨a, _, haj, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA
      obtain ⟨b, hbi, _, hbP, heq⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_reverse.mp hxB)
      have hfin : (⟨b, hbP⟩ : Fin P.length) = ⟨a, haP⟩ := List.nodup_iff_injective_get.mp hP.1 heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hCnd : (A ++ B).Nodup :=
      List.nodup_append.mpr ⟨hAp.1, hBp.1, fun x hxA y hyB hxy => hABdisj x hxA (hxy ▸ hyB)⟩
    have hClen : (A ++ B).length = P.length - (i - j) + 1 := by rw [List.length_append, hAlen, hBlen]; omega
    have h3 : 3 ≤ (A ++ B).length := by omega
    refine ⟨A ++ B, ⟨h3, hCnd, ?_⟩, hClen, ?_⟩
    · rintro ⟨k, hk⟩
      have hk' : k < (A ++ B).length := hk
      have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
      change H.Adj ((A ++ B)[k]'hk') ((A ++ B)[(k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)))
      by_cases hlast : k + 1 = (A ++ B).length
      · have hmod : (k + 1) % (A ++ B).length = 0 := by rw [hlast, Nat.mod_self]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        have h0 : A[(k + 1) % (A ++ B).length]'(by omega) = P[0]'hp_pos := by
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
        have hB_last : B[k - A.length]'(by omega) = P[i]'hi := by
          simp only [B, List.getElem_reverse]
          rw [sliceFwd_getElem (by omega) (by omega)]; congr 1
          rw [sliceFwd_length (by omega) (by omega)]; omega
        rw [h0, hB_last]; exact hadjI.symm
      · have hlt : k + 1 < (A ++ B).length := by omega
        have hmod : (k + 1) % (A ++ B).length = k + 1 := Nat.mod_eq_of_lt hlt
        by_cases hk1 : k + 1 < A.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          have h1' : A[(k + 1) % (A ++ B).length]'(by omega) = A[k + 1]'hk1 := by congr 1
          rw [h1']; exact (isChain_iff_get A).mp hAp.2 k hk1
        · by_cases hk2 : k + 1 = A.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hA_last : A[k]'(by omega) = P[j]'(by omega) := by
              rw [sliceFwd_getElem (by omega) (by omega)]; congr 1; omega
            have hB_first : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = P[P.length - 1]'(by omega) := by
              have hzero : (k + 1) % (A ++ B).length - A.length = 0 := by omega
              have hB0 : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = B[0]'(by omega) := by congr 1
              rw [hB0]; simp only [B, List.getElem_reverse]
              rw [sliceFwd_getElem (by omega) (by omega)]; congr 1
              rw [sliceFwd_length (by omega) (by omega)]; omega
            rw [hA_last, hB_first]; exact hadjJ
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have h1' : B[(k + 1) % (A ++ B).length - A.length]'(by omega) = B[(k - A.length) + 1]'(by omega) := by
              congr 1; omega
            rw [h1']; exact (isChain_iff_get B).mp hBp.2 (k - A.length) (by omega)
    · intro x hx
      rcases List.mem_append.mp hx with hxA | hxB
      · obtain ⟨a, _, _, haP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp hxA
        exact List.getElem_mem haP
      · obtain ⟨b, _, _, hbP, rfl⟩ := (mem_sliceFwd_iff (by omega) (by omega)).mp (List.mem_reverse.mp hxB)
        exact List.getElem_mem hbP
  let Iset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i + 1 < P.length, H.Adj (P[0]'hp_pos) (P[i + 1]'hi))
  let Jset : Finset ℕ := (Finset.range (P.length - 1)).filter (fun i =>
    ∃ hi : i < P.length, H.Adj (P[i]'hi) (P[P.length - 1]'(by omega)))
  have hI_card : Iset.card = N0idx.card := by
    refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hadj⟩
    · intro a _ b _ h; omega
    · intro k hk
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hk
      have hk0 : k ≠ 0 := fun h => h0_not_N0 (h ▸ hk)
      refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have hEq : P[k - 1 + 1]'(by omega) = P[k]'hlt := by congr 1; omega
      rw [hEq]; exact hadj
  have hJ_card : Jset.card = Nlidx.card := by
    refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hadj⟩
    · intro a _ b _ h; exact h
    · intro k hk
      obtain ⟨hr, hlt, hadj⟩ := Finset.mem_filter.mp hk
      have hkl : k ≠ P.length - 1 := fun h => hl_not_Nl (h ▸ hk)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt, hadj⟩, rfl⟩
  -- **Subcase 2a:** If `∃ i ∈ Iset ∩ Jset`, we get a cycle `C` of length `P.length` on `P`'s vertices!
  by_cases hHam : (Iset ∩ Jset).Nonempty
  · obtain ⟨i, hiIJ⟩ := hHam
    obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).1
    obtain ⟨_, hi0, hadjJ⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hiIJ).2
    obtain ⟨C, hC, hClen, hCsubP⟩ := hbuild_cross_cycle i (i + 1) (by omega) hi1 (by omega) hadjJ hadjI
    have hClen_eq : C.length = P.length := by omega
    exact ⟨C, hC, by omega⟩
  · -- `Iset` and `Jset` are DISJOINT!
    have hIJ_disj : Disjoint Iset Jset := Finset.not_nonempty_iff_eq_empty.mp hHam |> Finset.disjoint_iff_inter_eq_empty.mpr
    -- **Subcase 2b:** If `∃ j ∈ Jset, ∃ i ∈ Iset, j < i`, pick `(j, i)` minimizing `i - j`!
    by_cases hcross : ∃ j ∈ Jset, ∃ i ∈ Iset, j < i
    · have hex_d : ∃ d : ℕ, ∃ j ∈ Jset, ∃ i ∈ Iset, j < i ∧ i - j = d := by
        obtain ⟨j, hj, i, hi, hji⟩ := hcross; exact ⟨i - j, j, hj, i, hi, hji, rfl⟩
      let d := Nat.find hex_d
      obtain ⟨j, hjJ, i, hiI, hji, hd_eq⟩ := Nat.find_spec hex_d
      -- No `t` with `j < t < i` lies in `Iset ∪ Jset`!
      have hgap : ∀ t : ℕ, j < t → t < i → t ∉ Iset ∪ Jset := by
        intro t hjt hti htmem
        rcases Finset.mem_union.mp htmem with htI | htJ
        · exact Nat.find_min hex_d (by omega : t - j < d) ⟨j, hjJ, t, htI, hjt, rfl⟩
        · exact Nat.find_min hex_d (by omega : i - t < d) ⟨t, htJ, i, hiI, hti, rfl⟩
      -- Therefore `(Iset ∪ Jset)` is contained in `(range (P.length - 1)) \ (Ioo j i)`!
      have hcard_union : (Iset ∪ Jset).card = Iset.card + Jset.card := Finset.card_union_of_disjoint hIJ_disj
      have hsub_range : (Iset ∪ Jset) ∪ Finset.Ioo j i ⊆ Finset.range (P.length - 1) := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · rcases Finset.mem_union.mp h1 with hI | hJ
          · exact (Finset.mem_filter.mp hI).1
          · exact (Finset.mem_filter.mp hJ).1
        · have hi_lt := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
          have ht_lt := (Finset.mem_Ioo.mp h2).2
          exact Finset.mem_range.mpr (by omega)
      have hdisj_gap : Disjoint (Iset ∪ Jset) (Finset.Ioo j i) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        exact hgap t (Finset.mem_Ioo.mp ht2).1 (Finset.mem_Ioo.mp ht2).2 ht1
      have hle_p : (Iset ∪ Jset).card + (Finset.Ioo j i).card ≤ P.length - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj_gap]
        have := Finset.card_le_card hsub_range; rwa [Finset.card_range] at this
      have hIoo_card : (Finset.Ioo j i).card = i - j - 1 := by simp [Nat.card_Ioo]
      obtain ⟨_, hi1, hadjI⟩ := Finset.mem_filter.mp hiI
      obtain ⟨_, hj0, hadjJ⟩ := Finset.mem_filter.mp hjJ
      obtain ⟨C, hC, hClen, _⟩ := hbuild_cross_cycle j (i + 1) (by omega) hi1 (by omega) hadjJ hadjI
      exact ⟨C, hC, by omega⟩
    · -- **Subcase 2c:** Separated neighbors! Every `i ∈ Iset` and `j ∈ Jset` satisfy `i < j`!
      push Not at hcross
      have hN0_ne : N0idx.Nonempty := Finset.card_pos.mp (by omega)
      have hNl_ne : Nlidx.Nonempty := Finset.card_pos.mp (by omega)
      let r := N0idx.max' hN0_ne
      let s := Nlidx.min' hNl_ne
      have hr_mem : r ∈ N0idx := Finset.max'_mem N0idx hN0_ne
      have hs_mem : s ∈ Nlidx := Finset.min'_mem Nlidx hNl_ne
      have hr_pos : 0 < r := by
        by_contra h0; exact h0_not_N0 (by simpa [show r = 0 by omega] using hr_mem)
      have hs_lt : s + 1 < P.length := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
        have hne : s ≠ P.length - 1 := fun h => hl_not_Nl (h ▸ hs_mem)
        omega
      have hrs : r ≤ s := by
        have hr1_mem : r - 1 ∈ Iset := by
          obtain ⟨_, hrlt, hadj⟩ := Finset.mem_filter.mp hr_mem
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
          have hEq : P[r - 1 + 1]'(by omega) = P[r]'hrlt := by congr 1; omega
          rw [hEq]; exact hadj
        have hs_J : s ∈ Jset := by
          obtain ⟨_, hslt, hadj⟩ := Finset.mem_filter.mp hs_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hslt, hadj⟩
        have hle := hcross s hs_J (r - 1) hr1_mem
        have hne : r - 1 ≠ s := fun h => Finset.disjoint_left.mp hIJ_disj hr1_mem (h ▸ hs_J)
        omega
      -- Get minimal internally-disjoint bridge chain spanning `[r, s]`!
      obtain ⟨cs, hcs_ne, hcs_start, hcs_end, hcs_mono, hcs_skip, hcs_2bd, hcs_disj⟩ :=
        exists_minimal_bridge_chain h2c hP hr_pos hrs hs_lt
      -- Pick `r' = min {i ∈ N0idx | cs[0].a < i}` and `s' = max {i ∈ Nlidx | i < cs.last.b}`!
      let R'set := N0idx.filter (fun i => cs[0].a < i)
      let S'set := Nlidx.filter (fun i => i < cs[cs.length - 1].b)
      have hR'_ne : R'set.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hcs_start⟩⟩
      have hS'_ne : S'set.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs_mem, hcs_end⟩⟩
      let r' := R'set.min' hR'_ne
      let s' := S'set.max' hS'_ne
      have hr'_mem : r' ∈ R'set := Finset.min'_mem R'set hR'_ne
      have hs'_mem : s' ∈ S'set := Finset.max'_mem S'set hS'_ne
      have hr'a : cs[0].a < r' := (Finset.mem_filter.mp hr'_mem).2
      have hr'r : r' ≤ r := Finset.le_max' N0idx r' (Finset.mem_filter.mp hr'_mem).1
      have hs's : s ≤ s' := Finset.min'_le Nlidx s' (Finset.mem_filter.mp hs'_mem).1
      have hs'b : s' < cs[cs.length - 1].b := (Finset.mem_filter.mp hs'_mem).2
      obtain ⟨_, hr'_lt, hadj_r'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr'_mem).1
      obtain ⟨_, hs'_lt, hadj_s'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs'_mem).1
      obtain ⟨C, hC, hCcov⟩ := cycle_of_bridge_chain hP hr_pos hrs hs_lt cs hcs_ne hcs_start hcs_end
        hcs_mono hcs_skip hcs_2bd hcs_disj hr'a hr'r hadj_r' hs's hs'b hadj_s'
      -- Count vertices of `P` on `C`: ALL of `insert 0 N0idx` and ALL of `insert (P.length-1) Nlidx` lie in `C`!
      let S0 := insert 0 N0idx
      let Sl := insert (P.length - 1) Nlidx
      have hS0_card : S0.card = N0idx.card + 1 := by rw [Finset.card_insert_of_notMem h0_not_N0]
      have hSl_card : Sl.card = Nlidx.card + 1 := by rw [Finset.card_insert_of_notMem hl_not_Nl]
      -- `S0 ∩ Sl ⊆ {r}` (since every `i ∈ S0` has `i ≤ r` and every `j ∈ Sl` has `s ≤ j` and `r ≤ s`)!
      have hinter_le1 : (S0 ∩ Sl).card ≤ 1 := by
        have hsub : S0 ∩ Sl ⊆ {r} := by
          intro x hx
          have hx0 := (Finset.mem_inter.mp hx).1
          have hxl := (Finset.mem_inter.mp hx).2
          have hxr : x ≤ r := by
            rcases Finset.mem_insert.mp hx0 with rfl | hxN0
            · omega
            · exact Finset.le_max' N0idx x hxN0
          have hsx : s ≤ x := by
            rcases Finset.mem_insert.mp hxl with rfl | hxNl
            · omega
            · exact Finset.min'_le Nlidx x hxNl
          exact Finset.mem_singleton.mpr (by omega)
        calc (S0 ∩ Sl).card ≤ ({r} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton r
      have hunion_ge_k : k ≤ (S0 ∪ Sl).card := by
        have := Finset.card_union_add_card_inter S0 Sl; omega
      -- Every `i ∈ S0 ∪ Sl` has `P[i] ∈ C`, and `i ↦ P[i]` is injective!
      have hS_lt : ∀ i ∈ S0 ∪ Sl, i < P.length := by
        intro i hi
        rcases Finset.mem_union.mp hi with h0 | hl
        · rcases Finset.mem_insert.mp h0 with rfl | hN0
          · exact hp_pos
          · exact Finset.mem_range.mp (Finset.mem_filter.mp hN0).1
        · rcases Finset.mem_insert.mp hl with rfl | hNl
          · omega
          · exact Finset.mem_range.mp (Finset.mem_filter.mp hNl).1
      have hS_in_C : ∀ i (hi : i ∈ S0 ∪ Sl), P[i]'(hS_lt i hi) ∈ C := by
        intro i hi
        apply hCcov i (hS_lt i hi)
        rcases Finset.mem_union.mp hi with h0 | hl
        · rcases Finset.mem_insert.mp h0 with rfl | hN0
          · left; omega
          · by_cases hle : i ≤ cs[0].a
            · left; exact hle
            · right; left
              exact ⟨Finset.min'_le R'set i (Finset.mem_filter.mpr ⟨hN0, by omega⟩),
                     Finset.le_max' N0idx i hN0⟩
        · rcases Finset.mem_insert.mp hl with rfl | hNl
          · right; right; right; have := (cs[cs.length - 1]'(by omega)).hb; omega
          · by_cases hge : cs[cs.length - 1].b ≤ i
            · right; right; right; exact hge
            · right; right; left
              exact ⟨Finset.min'_le Nlidx i hNl,
                     Finset.le_max' S'set i (Finset.mem_filter.mpr ⟨hNl, by omega⟩)⟩
      have hClen_ge_k : k ≤ C.length := by
        have hcardC : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.2.1
        rw [← hcardC]
        calc k ≤ (S0 ∪ Sl).card := hunion_ge_k
          _ ≤ C.toFinset.card := by
            refine Finset.card_le_card_of_injOn (fun i => if hi : i < P.length then P[i]'hi else P[0]'hp_pos) ?_ ?_
            · intro i hi
              simp only [hS_lt i hi, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
              exact hS_in_C i hi
            · intro a ha b hb hab
              simp only [hS_lt a ha, hS_lt b hb, ↓reduceDIte] at hab
              have hfin : (⟨a, hS_lt a ha⟩ : Fin P.length) = ⟨b, hS_lt b hb⟩ :=
                List.nodup_iff_injective_get.mp hP.1 hab
              exact congrArg Fin.val hfin
      exact ⟨C, hC, by omega⟩

/-- A path on at least eleven vertices whose endpoint degrees on the path
sum to eleven forces a cycle of length at least eleven. -/
theorem path_lemma {W : Type} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) {P : List W} (hP : IsSimplePath H P)
    (hl : 11 ≤ P.length)
    (hd : 11 ≤ deg H P.toFinset (P[0]'(by omega)) +
      deg H P.toFinset (P[P.length-1]'(by omega))) :
    ∃ C : List W, IsSimpleCycle H C ∧ 11 ≤ C.length := by
  obtain ⟨C,c,h⟩ := path_lemma_k h2c hP (by omega) (by omega) hd
  exact ⟨C,c,by omega⟩

end C11Extremal.Kopylov
