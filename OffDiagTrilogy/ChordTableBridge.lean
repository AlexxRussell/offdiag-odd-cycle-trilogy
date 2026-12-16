module

public import Mathlib
public import OffDiagTrilogy.CertSoundnessBase
public import OffDiagTrilogy.ChordTableCert

@[expose] public section

/-!
# Soundness Bridge for Certificate 8.1 (`C_{11}`–`C_{14}` Chord Tables)

Converts the pure-`[propext]` `by decide` certificates in `ChordTableCert.lean` into
standard `SimpleGraph (Fin ℓ)` theorems (`chord_table_11`, `chord_table_12`, `chord_table_13`,
`chord_table_14`) with **ZERO `sorry`, ZERO `native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`**.
-/

namespace R3C9ChordBridge

open SimpleGraph R3C9CertBase

/-- A simple path of `edges` edges (`edges + 1` vertices) from `u` to `v` in `H`. -/
def HasSimplePathOfLen {V : Type*} (H : SimpleGraph V) (edges : ℕ) (u v : V) : Prop :=
  ∃ L : List V, IsSimplePath H L ∧ ∃ hlen : L.length = edges + 1,
    L[0]'(by omega) = u ∧ L[edges]'(by omega) = v

lemma hasSimplePathOfLen_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {edges : ℕ} {u v : V} (hp : HasSimplePathOfLen G edges u v) :
    HasSimplePathOfLen H edges (e u) (e v) := by
  obtain ⟨L, ⟨hnd, hch⟩, hlen, h0, hl⟩ := hp
  refine ⟨L.map e, ⟨hnd.map e.injective, ?_⟩, by simp [hlen], ?_, ?_⟩
  · rw [isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact e.map_rel_iff.mpr ((isChain_iff_getElem L).mp hch i hi)
  · simp [h0]
  · simp [hl]

/-! ## Generic Chord Table Certificate Engine -/

structure ChordSpec (N nC maxE tripleLim : ℕ) where
  hN : 10 ≤ N
  hmaxE : N ≤ maxE
  htripLim : N ≤ tripleLim
  chords : Array (Nat × Nat)
  dParams : Array (Nat × Bool)
  dChordMap : Array (Array Nat)
  masks : Array Nat
  trans : Array (Array (Nat × Nat × Nat))
  topIdxs : Array Nat
  topTripleWits : Array (List (Nat × Nat × Nat))

def dPermVal (N r : Nat) (flip : Bool) (u : Nat) : Nat :=
  if flip then (r + N - u) % N else (r + u) % N

lemma dPermFun_val {N : ℕ} (hN : 0 < N) (r : ℕ) (flip : Bool) (i : Fin N) :
    (dPermFun N hN r flip i).val = dPermVal N r flip i.val := by
  cases flip <;> rfl

namespace ChordSpec

variable {N nC maxE tripleLim : ℕ} (S : ChordSpec N nC maxE tripleLim)

def adjNat (m : Nat) : Nat :=
  let base := (List.range N).foldl (fun acc i =>
    let j := (i + 1) % N
    acc ||| (1 <<< (N * i + j)) ||| (1 <<< (N * j + i))) 0
  (List.range nC).foldl (fun acc k =>
    if m.testBit k then
      let (u, v) := S.chords[k]!
      acc ||| (1 <<< (N * u + v)) ||| (1 <<< (N * v + u))
    else acc) base

def popc (_S : ChordSpec N nC maxE tripleLim) (m : Nat) : Nat :=
  (List.range nC).foldl (fun acc k => if m.testBit k then acc + 1 else acc) 0

def applyD (S : ChordSpec N nC maxE tripleLim) (m dIdx : Nat) : Nat :=
  let mp := S.dChordMap[dIdx]!
  (List.range nC).foldl (fun acc k => if m.testBit k then acc ||| (1 <<< mp[k]!) else acc) 0

def checkEntry (S : ChordSpec N nC maxE tripleLim) (idx : Nat) : Bool :=
  let m := S.masks[idx]!
  let adj := S.adjNat m
  let row := S.trans[idx]!
  (S.popc m <= maxE - N) &&
  (List.range nC).all (fun c =>
    if m.testBit c then true
    else
      let (kind, a, b) := row[c]!
      let (u, v) := S.chords[c]!
      if kind == 1 then (9 <= a && a < N && checkPathN N adj b (a - 1) u v)
      else if kind == 2 then (a < S.masks.size && b < 2 * N && S.applyD (m ||| (1 <<< c)) b == S.masks[a]!)
      else false)

def checkAllEntries (S : ChordSpec N nC maxE tripleLim) : Bool :=
  (0 < S.masks.size) && (S.masks[0]! == 0) && (List.range S.masks.size).all S.checkEntry

def checkTripleWit (_S : ChordSpec N nC maxE tripleLim) (adj sm L pw : Nat) : Bool :=
  let u0 := pw &&& 15
  let uEnd := (pw >>> (4 * (L - 2))) &&& 15
  9 <= L && L < N && u0 != uEnd && sm.testBit u0 && sm.testBit uEnd &&
    checkPathN N adj pw (L - 2) u0 uEnd

def checkTriplesLockstep (S : ChordSpec N nC maxE tripleLim) (adj : Nat) : List Nat → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | sm :: sRest, (sm', L, pw) :: wRest =>
    sm == sm' && S.checkTripleWit adj sm L pw && S.checkTriplesLockstep adj sRest wRest
  | _, _ => false

def allTripleMasks (_S : ChordSpec N nC maxE tripleLim) : List Nat :=
  (List.range N).flatMap (fun a =>
    (List.range N).flatMap (fun b =>
      if b <= a then [] else
      (List.range N).filterMap (fun c =>
        if c <= b then none else some ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)))))

def checkTriplesFor (S : ChordSpec N nC maxE tripleLim) (pos : Nat) : Bool :=
  let idx := S.topIdxs[pos]!
  let m := S.masks[idx]!
  let adj := S.adjNat m
  S.checkTriplesLockstep adj S.allTripleMasks S.topTripleWits[pos]!

def checkTopCoverage (S : ChordSpec N nC maxE tripleLim) : Bool :=
  (List.range S.masks.size).all (fun idx =>
    if S.popc S.masks[idx]! <= tripleLim - N then true
    else (List.range S.topIdxs.size).any (fun pos => S.topIdxs[pos]! == idx))

def checkAllTriples (S : ChordSpec N nC maxE tripleLim) : Bool :=
  S.checkTopCoverage && (List.range S.topIdxs.size).all S.checkTriplesFor

/-- Finite structural validity of `chords` (checked in <0.01s by `by decide` per `N`). -/
def chordsValid : Bool :=
  (S.chords.size == nC) &&
  (List.range nC).all (fun k =>
    let (u, v) := S.chords[k]!
    u < v && v < N && N - 7 <= v - u && v - u <= 7) &&
  (List.range nC).all (fun k1 =>
    (List.range nC).all (fun k2 =>
      k1 == k2 || S.chords[k1]! != S.chords[k2]!)) &&
  (List.range N).all (fun u =>
    (List.range N).all (fun v =>
      if u < v && N - 7 <= v - u && v - u <= 7 then
        (List.range nC).any (fun k => S.chords[k]! == (u, v))
      else true))

/-- Finite structural validity of `dParams` and `dChordMap` (checked in <0.01s by `by decide` per `N`). -/
def dMapValid : Bool :=
  (S.dParams.size == 2 * N) &&
  (S.dChordMap.size == 2 * N) &&
  (List.range (2 * N)).all (fun d =>
    let (r, flip) := S.dParams[d]!
    let mp := S.dChordMap[d]!
    (mp.size == nC) &&
    (List.range nC).all (fun k =>
      let j := mp[k]!
      let (u, v) := S.chords[k]!
      let (u', v') := S.chords[j]!
      let u2 := dPermVal N r flip u
      let v2 := dPermVal N r flip v
      j < nC && ((u2 == u' && v2 == v') || (u2 == v' && v2 == u'))) &&
    (List.range nC).all (fun k1 =>
      (List.range nC).all (fun k2 =>
        k1 == k2 || mp[k1]! != mp[k2]!)))

/-! ### Extraction helpers from `chordsValid` and `dMapValid` -/

lemma chords_bounds (hcv : S.chordsValid = true) {k : ℕ} (hk : k < nC) :
    (S.chords[k]!).1 < (S.chords[k]!).2 ∧ (S.chords[k]!).2 < N ∧
    N - 7 ≤ (S.chords[k]!).2 - (S.chords[k]!).1 ∧ (S.chords[k]!).2 - (S.chords[k]!).1 ≤ 7 := by
  simp only [chordsValid, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hcv
  have h := hcv.1.1.2 k hk
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma chords_inj (hcv : S.chordsValid = true) {k1 k2 : ℕ} (hk1 : k1 < nC) (hk2 : k2 < nC)
    (heq : S.chords[k1]! = S.chords[k2]!) : k1 = k2 := by
  simp only [chordsValid, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcv
  have h := hcv.1.2 k1 hk1 k2 hk2
  rcases h with h1 | h2
  · exact h1
  · exact False.elim (h2 heq)

lemma chords_complete (hcv : S.chordsValid = true) {u v : ℕ} (hu : u < N) (hv : v < N)
    (huv : u < v) (hlo : N - 7 ≤ v - u) (hhi : v - u ≤ 7) :
    ∃ k < nC, S.chords[k]! = (u, v) := by
  simp only [chordsValid, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcv
  have h := hcv.2 u hu v hv
  have hcond : (decide (u < v) = true ∧ decide (N - 7 ≤ v - u) = true) ∧ decide (v - u ≤ 7) = true := by
    simp [huv, hlo, hhi]
  rw [if_pos hcond] at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hkeq⟩ := h
  exact ⟨k, List.mem_range.mp hk, beq_iff_eq.mp hkeq⟩

lemma dMap_spec (hdm : S.dMapValid = true) {d : ℕ} (hd : d < 2 * N) {k : ℕ} (hk : k < nC) :
    let (r, flip) := S.dParams[d]!
    let j := (S.dChordMap[d]!)[k]!
    let (u, v) := S.chords[k]!
    let (u', v') := S.chords[j]!
    j < nC ∧
    ((dPermVal N r flip u = u' ∧ dPermVal N r flip v = v') ∨
     (dPermVal N r flip u = v' ∧ dPermVal N r flip v = u')) := by
  simp only [dMapValid, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hdm
  have hd_ok := hdm.2 d hd
  have hk_ok := hd_ok.1.2 k hk
  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hk_ok

lemma dMap_inj (hdm : S.dMapValid = true) {d : ℕ} (hd : d < 2 * N) {k1 k2 : ℕ}
    (hk1 : k1 < nC) (hk2 : k2 < nC) (heq : (S.dChordMap[d]!)[k1]! = (S.dChordMap[d]!)[k2]!) :
    k1 = k2 := by
  simp only [dMapValid, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hdm
  have hd_ok := hdm.2 d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hd_ok
  rcases hd_ok.2 k1 hk1 k2 hk2 with h1 | h2
  · exact h1
  · exact False.elim (h2 heq)

/-! ### Chord bitmask of a graph `H : SimpleGraph (Fin N)` -/

noncomputable def maskOf (H : SimpleGraph (Fin N)) : Nat :=
  letI := Classical.decRel H.Adj
  (List.range nC).foldl (fun acc k =>
    let (u, v) := S.chords[k]!
    if hu : u < N then
      if hv : v < N then
        if H.Adj ⟨u, hu⟩ ⟨v, hv⟩ then acc ||| (1 <<< k) else acc
      else acc
    else acc) 0

lemma maskOf_testBit (hcv : S.chordsValid = true) (H : SimpleGraph (Fin N)) (k : ℕ) :
    (S.maskOf H).testBit k = true ↔
      ∃ _hk : k < nC,
        ∃ (hu : (S.chords[k]!).1 < N) (hv : (S.chords[k]!).2 < N),
          H.Adj ⟨(S.chords[k]!).1, hu⟩ ⟨(S.chords[k]!).2, hv⟩ := by
  classical
  unfold maskOf
  let p : ℕ → Bool := fun j =>
    let (u, v) := S.chords[j]!
    if hu : u < N then if hv : v < N then decide (H.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false else false
  have hfold :
      (List.range nC).foldl (fun acc j =>
        let (u, v) := S.chords[j]!
        if hu : u < N then if hv : v < N then if H.Adj ⟨u, hu⟩ ⟨v, hv⟩ then acc ||| (1 <<< j) else acc
        else acc else acc) 0 =
      (List.range nC).foldl (fun acc j => if p j then acc ||| (1 <<< j) else acc) 0 := by
    congr 1; funext acc j; dsimp only [p]
    split_ifs <;> simp_all
  rw [hfold, foldl_or_if_testBit_range]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, hpj, hbit⟩
    rw [Nat.testBit_shiftLeft] at hbit
    have hjk : j = k := by
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, Bool.and_eq_true] at hbit
      omega
    subst hjk
    have hb := S.chords_bounds hcv hj
    dsimp only [p] at hpj
    have hu : (S.chords[j]!).1 < N := by omega
    have hv : (S.chords[j]!).2 < N := by omega
    simp only [hu, hv, ↓reduceDIte, decide_eq_true_eq] at hpj
    exact ⟨hj, hu, hv, hpj⟩
  · rintro ⟨hk, hu, hv, hadj⟩
    refine ⟨k, hk, ?_, testBit_one_shiftLeft_self k⟩
    dsimp only [p]
    simp only [hu, hv, ↓reduceDIte, decide_eq_true_eq]
    exact hadj

lemma maskOf_testBit_eq_false_of_ge (hcv : S.chordsValid = true) (H : SimpleGraph (Fin N))
    {k : ℕ} (hk : nC ≤ k) : (S.maskOf H).testBit k = false := by
  cases h : (S.maskOf H).testBit k
  · rfl
  · obtain ⟨hlt, _⟩ := (S.maskOf_testBit hcv H k).mp h
    omega

lemma adjNat_testBit_sound (hcv : S.chordsValid = true) {H : SimpleGraph (Fin N)}
    (hcyc : ∀ i : Fin N, H.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by have := S.hN; omega)⟩)
    (a b : Fin N) (hbit : (S.adjNat (S.maskOf H)).testBit (N * a.val + b.val) = true) :
    H.Adj a b := by
  unfold adjNat at hbit
  have h1 : ∀ (init : Nat),
      ((List.range nC).foldl (fun acc k =>
        if (S.maskOf H).testBit k then
          let (u, v) := S.chords[k]!
          acc ||| (1 <<< (N * u + v)) ||| (1 <<< (N * v + u))
        else acc) init).testBit (N * a.val + b.val) =
      (init.testBit (N * a.val + b.val) ||
        (List.range nC).any (fun k =>
          (S.maskOf H).testBit k &&
            ((1 <<< (N * (S.chords[k]!).1 + (S.chords[k]!).2)) ||| (1 <<< (N * (S.chords[k]!).2 + (S.chords[k]!).1))).testBit (N * a.val + b.val))) := by
    intro init
    have heq : (fun acc k =>
        if (S.maskOf H).testBit k then
          let (u, v) := S.chords[k]!
          acc ||| (1 <<< (N * u + v)) ||| (1 <<< (N * v + u))
        else acc) =
      (fun acc k =>
        if (S.maskOf H).testBit k then
          acc ||| ((1 <<< (N * (S.chords[k]!).1 + (S.chords[k]!).2)) ||| (1 <<< (N * (S.chords[k]!).2 + (S.chords[k]!).1)))
        else acc) := by
      funext acc k; split_ifs <;> simp [Nat.or_assoc]
    rw [heq]; exact foldl_or_if_testBit_range nC _ _ _ init
  have h2 :
      ((List.range N).foldl (fun acc i =>
        let j := (i + 1) % N
        acc ||| (1 <<< (N * i + j)) ||| (1 <<< (N * j + i))) 0).testBit (N * a.val + b.val) =
      ((0 : Nat).testBit (N * a.val + b.val) ||
        (List.range N).any (fun i =>
          ((1 <<< (N * i + (i + 1) % N)) ||| (1 <<< (N * ((i + 1) % N) + i))).testBit (N * a.val + b.val))) := by
    have heq : (fun acc i =>
        let j := (i + 1) % N
        acc ||| (1 <<< (N * i + j)) ||| (1 <<< (N * j + i))) =
      (fun acc i =>
        acc ||| ((1 <<< (N * i + (i + 1) % N)) ||| (1 <<< (N * ((i + 1) % N) + i)))) := by
      funext acc i; simp [Nat.or_assoc]
    rw [heq]; exact foldl_or_testBit_range N _ _ 0
  dsimp only at hbit
  rw [h1, h2] at hbit
  simp only [Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq] at hbit
  rcases hbit with ⟨i, hi, hpair⟩ | ⟨k, hk, hmk, hpair⟩
  · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : N * a.val + b.val = N * i + (i + 1) % N := by omega
      have hmod_lt : (i + 1) % N < N := Nat.mod_lt _ (by have := S.hN; omega)
      have hai : a.val = i := by
        have hq := congrArg (· / N) heq
        rw [Nat.mul_add_div (by have := S.hN; omega), Nat.mul_add_div (by have := S.hN; omega),
            Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt hmod_lt] at hq
        omega
      have hbi : b.val = (i + 1) % N := by rw [hai] at heq; omega
      have ha : a = ⟨i, hi⟩ := Fin.ext hai
      have hb : b = ⟨(i + 1) % N, hmod_lt⟩ := Fin.ext hbi
      rw [ha, hb]; exact hcyc ⟨i, hi⟩
    · have heq : N * a.val + b.val = N * ((i + 1) % N) + i := by omega
      have hmod_lt : (i + 1) % N < N := Nat.mod_lt _ (by have := S.hN; omega)
      have hai : a.val = (i + 1) % N := by
        have hq := congrArg (· / N) heq
        rw [Nat.mul_add_div (by have := S.hN; omega), Nat.mul_add_div (by have := S.hN; omega),
            Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt hi] at hq
        omega
      have hbi : b.val = i := by rw [hai] at heq; omega
      have ha : a = ⟨(i + 1) % N, hmod_lt⟩ := Fin.ext hai
      have hb : b = ⟨i, hi⟩ := Fin.ext hbi
      rw [ha, hb]; exact (hcyc ⟨i, hi⟩).symm
  · obtain ⟨_, hu, hv, hadj⟩ := (S.maskOf_testBit hcv H k).mp hmk
    set u := (S.chords[k]!).1
    set v := (S.chords[k]!).2
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : N * a.val + b.val = N * u + v := by omega
      have hau : a.val = u := by
        have hq := congrArg (· / N) heq
        rw [Nat.mul_add_div (by have := S.hN; omega), Nat.mul_add_div (by have := S.hN; omega),
            Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt (show v < N from hv)] at hq
        omega
      have hbv : b.val = v := by rw [hau] at heq; omega
      rw [show a = ⟨u, hu⟩ from Fin.ext hau, show b = ⟨v, hv⟩ from Fin.ext hbv]
      exact hadj
    · have heq : N * a.val + b.val = N * v + u := by omega
      have hav : a.val = v := by
        have hq := congrArg (· / N) heq
        rw [Nat.mul_add_div (by have := S.hN; omega), Nat.mul_add_div (by have := S.hN; omega),
            Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt (show u < N from hu)] at hq
        omega
      have hbu : b.val = u := by rw [hav] at heq; omega
      rw [show a = ⟨v, hv⟩ from Fin.ext hav, show b = ⟨u, hu⟩ from Fin.ext hbu]
      exact hadj.symm

lemma edgeFinset_card_eq (hcv : S.chordsValid = true) {H : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin N, H.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by have := S.hN; omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H)) :
    H.edgeFinset.card = N + S.popc (S.maskOf H) := by
  have hN := S.hN
  have hmaxE := S.hmaxE
  have htripLim := S.htripLim
  rw [edgeFinset_card_eq_upper_pairs H]
  let E := (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
  let Ecyc := E.filter (fun p => p.2.val - p.1.val = 1 ∨ p.2.val - p.1.val = N - 1)
  let Ech  := E.filter (fun p => ¬ (p.2.val - p.1.val = 1 ∨ p.2.val - p.1.val = N - 1))
  have hpart : E.card = Ecyc.card + Ech.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hEcyc : Ecyc.card = N := by
    have hEcyc_univ : (Finset.univ : Finset (Fin N)).card = Ecyc.card := by
      refine Finset.card_bij (fun (i : Fin N) _ =>
        if hi : i.val + 1 < N then (i, ⟨i.val + 1, hi⟩) else (⟨0, by omega⟩, i)) ?_ ?_ ?_
      · intro i _
        by_cases hi : i.val + 1 < N
        · simp only [hi, ↓reduceDIte, Ecyc, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩
          have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt hi
          have hfin : (⟨i.val + 1, hi⟩ : Fin N) = ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
          rw [hfin]; exact hcyc i
        · have hieq : i.val = N - 1 := by omega
          simp only [hi, ↓reduceDIte, Ecyc, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨⟨by omega, ?_⟩, Or.inr (by omega)⟩
          have hmod : (i.val + 1) % N = 0 := by rw [show i.val + 1 = N by omega, Nat.mod_self]
          have hfin : (⟨0, by omega⟩ : Fin N) = ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
          rw [hfin]; exact (hcyc i).symm
      · intro i1 _ i2 _ heq
        by_cases h1 : i1.val + 1 < N <;> by_cases h2 : i2.val + 1 < N
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq; exact heq.1
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
          have hv1 : i1.val = 0 := congrArg Fin.val heq.1
          have hv2 : i1.val + 1 = i2.val := congrArg Fin.val heq.2
          omega
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
          have hv1 : 0 = i2.val := congrArg Fin.val heq.1
          have hv2 : i1.val = i2.val + 1 := congrArg Fin.val heq.2
          omega
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq; exact heq.2
      · intro p hp
        simp only [Ecyc, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        rcases hp.2 with h1 | hN1
        · refine ⟨p.1, Finset.mem_univ _, ?_⟩
          have hlt : p.1.val + 1 < N := by omega
          simp only [hlt, ↓reduceDIte]
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
        · refine ⟨p.2, Finset.mem_univ _, ?_⟩
          have hnot : ¬ (p.2.val + 1 < N) := by omega
          simp only [hnot, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    rw [Finset.card_univ, Fintype.card_fin] at hEcyc_univ
    exact hEcyc_univ.symm
  have hEch : Ech.card = S.popc (S.maskOf H) := by
    unfold popc
    rw [foldl_add_boole_range]
    symm
    refine Finset.card_bij (fun k hk =>
      have hk_lt : k < nC := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hb := S.chords_bounds hcv hk_lt
      (⟨(S.chords[k]!).1, by omega⟩, ⟨(S.chords[k]!).2, by omega⟩)) ?_ ?_ ?_
    · intro k hk
      have hk_lt : k < nC := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hmk : (S.maskOf H).testBit k = true := (Finset.mem_filter.mp hk).2
      have hb := S.chords_bounds hcv hk_lt
      obtain ⟨_, hu, hv, hadj⟩ := (S.maskOf_testBit hcv H k).mp hmk
      simp only [Ech, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hb.1, hadj⟩, by omega⟩
    · intro k1 hk1 k2 hk2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hk2).1
      have hfst : (S.chords[k1]!).1 = (S.chords[k2]!).1 := congrArg (fun x => x.1.val) heq
      have hsnd : (S.chords[k1]!).2 = (S.chords[k2]!).2 := congrArg (fun x => x.2.val) heq
      exact S.chords_inj hcv h1 h2 (Prod.ext hfst hsnd)
    · intro p hp
      simp only [Ech, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      have hdist := chord_dist_allowed hN hcyc hno hp.1.1 hp.1.2
      rcases hdist with h1 | hN1 | ⟨hlo, hhi⟩
      · exact False.elim (hp.2 (Or.inl h1))
      · exact False.elim (hp.2 (Or.inr hN1))
      · obtain ⟨k, hk, hkeq⟩ := S.chords_complete hcv p.1.isLt p.2.isLt hp.1.1 hlo hhi
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, ?_⟩
        · rw [S.maskOf_testBit hcv H k]
          refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
          have h1 : (⟨(S.chords[k]!).1, by simp [hkeq]⟩ : Fin N) = p.1 := Fin.ext (by simp [hkeq])
          have h2 : (⟨(S.chords[k]!).2, by simp [hkeq]⟩ : Fin N) = p.2 := Fin.ext (by simp [hkeq])
          rw [h1, h2]; exact hp.1.2
        · exact Prod.ext (Fin.ext (by simp [hkeq])) (Fin.ext (by simp [hkeq]))
  change E.card = N + S.popc (S.maskOf H)
  omega

lemma applyD_maskOf (hcv : S.chordsValid = true) (hdm : S.dMapValid = true)
    (H : SimpleGraph (Fin N)) {d : ℕ} (hd : d < 2 * N) :
    S.applyD (S.maskOf H) d =
      S.maskOf (H.comap (dPerm N (by have := S.hN; omega) (S.dParams[d]!).1 (S.dParams[d]!).2).symm) := by
  have hN := S.hN
  set r := (S.dParams[d]!).1
  set flip := (S.dParams[d]!).2
  set e := dPerm N (by omega) r flip
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  unfold applyD
  rw [foldl_or_if_testBit_range]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
  change (∃ k < nC, (S.maskOf H).testBit k = true ∧ (S.dChordMap[d]!)[k]! ≤ j ∧ j - (S.dChordMap[d]!)[k]! = 0) ↔
      (S.maskOf (H.comap e.symm)).testBit j = true
  rw [S.maskOf_testBit hcv (H.comap e.symm) j]
  constructor
  · rintro ⟨k, hk, hmk, hjeq⟩
    have hj_eq : (S.dChordMap[d]!)[k]! = j := by omega
    obtain ⟨hj_lt, hmap⟩ := S.dMap_spec hdm hd hk
    rw [hj_eq] at hj_lt hmap
    obtain ⟨_, hu, hv, hadj⟩ := (S.maskOf_testBit hcv H k).mp hmk
    have hbj := S.chords_bounds hcv hj_lt
    refine ⟨hj_lt, by omega, by omega, ?_⟩
    change H.Adj (e.symm ⟨(S.chords[j]!).1, by omega⟩) (e.symm ⟨(S.chords[j]!).2, by omega⟩)
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he1 : e ⟨(S.chords[k]!).1, hu⟩ = ⟨(S.chords[j]!).1, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(S.chords[k]!).2, hv⟩ = ⟨(S.chords[j]!).2, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply]; exact hadj
    · have he1 : e ⟨(S.chords[k]!).1, hu⟩ = ⟨(S.chords[j]!).2, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(S.chords[k]!).2, hv⟩ = ⟨(S.chords[j]!).1, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply]; exact hadj.symm
  · rintro ⟨hj_lt, hu', hv', hadj'⟩
    have hsurj : ∃ k < nC, (S.dChordMap[d]!)[k]! = j := by
      let f : Fin nC → Fin nC := fun x => ⟨(S.dChordMap[d]!)[x.val]!, (S.dMap_spec hdm hd x.isLt).1⟩
      have hinj : Function.Injective f := fun a b hab =>
        Fin.ext (S.dMap_inj hdm hd a.isLt b.isLt (congrArg Fin.val hab))
      obtain ⟨⟨k, hk⟩, hfk⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨j, hj_lt⟩
      exact ⟨k, hk, congrArg Fin.val hfk⟩
    obtain ⟨k, hk, hkj⟩ := hsurj
    obtain ⟨_, hmap⟩ := S.dMap_spec hdm hd hk
    rw [hkj] at hmap
    have hbk := S.chords_bounds hcv hk
    refine ⟨k, hk, ?_, by omega⟩
    rw [S.maskOf_testBit hcv H k]
    refine ⟨hk, by omega, by omega, ?_⟩
    change H.Adj (e.symm ⟨(S.chords[j]!).1, hu'⟩) (e.symm ⟨(S.chords[j]!).2, hv'⟩) at hadj'
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he1 : e ⟨(S.chords[k]!).1, by omega⟩ = ⟨(S.chords[j]!).1, hu'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(S.chords[k]!).2, by omega⟩ = ⟨(S.chords[j]!).2, hv'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply] at hadj'; exact hadj'
    · have he1 : e ⟨(S.chords[k]!).1, by omega⟩ = ⟨(S.chords[j]!).2, hv'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(S.chords[k]!).2, by omega⟩ = ⟨(S.chords[j]!).1, hu'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal N r flip (S.chords[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply] at hadj'; exact hadj'.symm

/-- **Canonical Classification Theorem:** Every `C_9..C_{N-1}`-free supergraph of `C_N` is
    dihedrally isomorphic to `S.masks[idx]!` for some `idx < S.masks.size`. -/
theorem canonical_classification (hcv : S.chordsValid = true) (hdm : S.dMapValid = true)
    (hent : S.checkAllEntries = true) :
    ∀ (p : ℕ) (H : SimpleGraph (Fin N)),
      (∀ i : Fin N, H.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by have := S.hN; omega)⟩) →
      (∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H)) →
      S.popc (S.maskOf H) = p →
      ∃ idx < S.masks.size, ∃ e : Equiv.Perm (Fin N),
        S.maskOf (H.comap e.symm) = S.masks[idx]! ∧
        (∀ i : Fin N, (H.comap e.symm).Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by have := S.hN; omega)⟩) := by
  have hN := S.hN
  have hmaxE := S.hmaxE
  have htripLim := S.htripLim
  simp only [checkAllEntries, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hent
  obtain ⟨⟨hsz_pos, hmask0⟩, hall_ent⟩ := hent
  intro p
  induction p with
  | zero =>
    intro H hcyc _ hpop
    refine ⟨0, hsz_pos, Equiv.refl _, ?_, hcyc⟩
    have hcomap : H.comap (Equiv.refl (Fin N)).symm = H := rfl
    rw [hcomap, hmask0]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < nC
    · cases hbit : (S.maskOf H).testBit k
      · rfl
      · exfalso
        unfold popc at hpop
        rw [foldl_add_boole_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hpop
        exact (hpop (Finset.mem_range.mpr hk)) hbit
    · exact S.maskOf_testBit_eq_false_of_ge hcv H (by omega)
  | succ q ih =>
    intro H hcyc hno hpop
    -- Pick a chord `c < nC` present in `H`
    have hnonempty : ((Finset.range nC).filter (fun k => (S.maskOf H).testBit k = true)).Nonempty := by
      rw [← Finset.card_pos]
      unfold popc at hpop
      rw [foldl_add_boole_range] at hpop
      omega
    obtain ⟨c, hc_mem⟩ := hnonempty
    have hc_lt : c < nC := Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1
    have hc_bit : (S.maskOf H).testBit c = true := (Finset.mem_filter.mp hc_mem).2
    have hbc := S.chords_bounds hcv hc_lt
    set u := (S.chords[c]!).1
    set v := (S.chords[c]!).2
    have hu : u < N := by omega
    have hv : v < N := by omega
    -- Delete chord `(u, v)` from `H` to form `H'`
    let H' : SimpleGraph (Fin N) := {
      Adj := fun a b => H.Adj a b ∧ ¬ ((a.val = u ∧ b.val = v) ∨ (a.val = v ∧ b.val = u))
      symm := ⟨fun a b h => ⟨h.1.symm, fun h' => h.2 (by tauto)⟩⟩
      loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩
    }
    have hH'le : H' ≤ H := fun _ _ h => h.1
    have hcyc' : ∀ i : Fin N, H'.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      refine ⟨hcyc i, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · dsimp only at h2
        by_cases hi : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt hi] at h2; omega
        · rw [show i.val + 1 = N by omega, Nat.mod_self] at h2; omega
      · dsimp only at h2
        by_cases hi : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt hi] at h2; omega
        · rw [show i.val + 1 = N by omega, Nat.mod_self] at h2; omega
    have hno' : ∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H') := by
      intro k hk9 hkN ⟨cop⟩
      exact hno k hk9 hkN ⟨⟨(SimpleGraph.Hom.ofLE hH'le).comp cop.toHom, cop.injective⟩⟩
    have hfilter_eq :
        (Finset.range nC).filter (fun k => (S.maskOf H').testBit k = true) =
        ((Finset.range nC).filter (fun k => (S.maskOf H).testBit k = true)).erase c := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨hk, hbit'⟩
        obtain ⟨_, hu_k, hv_k, hadj'⟩ := (S.maskOf_testBit hcv H' k).mp hbit'
        refine ⟨?_, hk, (S.maskOf_testBit hcv H k).mpr ⟨hk, hu_k, hv_k, hadj'.1⟩⟩
        intro hkc; subst hkc
        exact hadj'.2 (Or.inl ⟨rfl, rfl⟩)
      · rintro ⟨hne, hk, hbit⟩
        obtain ⟨_, hu_k, hv_k, hadj⟩ := (S.maskOf_testBit hcv H k).mp hbit
        refine ⟨hk, (S.maskOf_testBit hcv H' k).mpr ⟨hk, hu_k, hv_k, hadj, ?_⟩⟩
        have hbk := S.chords_bounds hcv hk
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne (S.chords_inj hcv hk hc_lt (Prod.ext h1 h2))
        · dsimp only at h1 h2; omega
    have hpop' : S.popc (S.maskOf H') = q := by
      unfold popc at hpop ⊢
      rw [foldl_add_boole_range] at hpop ⊢
      rw [hfilter_eq, Finset.card_erase_of_mem hc_mem]
      omega
    obtain ⟨idx, hidx, e, hmask1', hcyc1'⟩ := ih H' hcyc' hno' hpop'
    -- Push `H` forward by `e` to get `H1 := H.comap e.symm`
    let H1 := H.comap e.symm
    have hcyc1 : ∀ i : Fin N, H1.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
      fun i => hH'le (hcyc1' i)
    have hno1 : ∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H1) := by
      intro k hk9 hkN hsub
      exact hno k hk9 hkN ((isContained_of_iso (pushGraphIso H e)).mp hsub)
    -- Locate the image chord `{e u, e v}` in `H1`
    obtain ⟨_, _, _, hadj_uv⟩ := (S.maskOf_testBit hcv H c).mp hc_bit
    set eu := e ⟨u, hu⟩
    set ev := e ⟨v, hv⟩
    have hadj1_e : H1.Adj eu ev := by
      change H.Adj (e.symm (e ⟨u, hu⟩)) (e.symm (e ⟨v, hv⟩))
      simp only [Equiv.symm_apply_apply]; exact hadj_uv
    have hne_e : eu ≠ ev := H1.ne_of_adj hadj1_e
    have hnot1'_e : ¬ (H'.comap e.symm).Adj eu ev := by
      intro h
      change H'.Adj (e.symm (e ⟨u, hu⟩)) (e.symm (e ⟨v, hv⟩)) at h
      simp only [Equiv.symm_apply_apply] at h
      exact h.2 (Or.inl ⟨rfl, rfl⟩)
    -- Order `(eu, ev)` as `(a1, b1)` with `a1.val < b1.val`
    have hpair_chord : ∃ c1 < nC,
        (S.chords[c1]! = (eu.val, ev.val) ∨ S.chords[c1]! = (ev.val, eu.val)) := by
      have hne_val : eu.val ≠ ev.val := fun h => hne_e (Fin.ext h)
      by_cases hlt : eu.val < ev.val
      · have hdist := chord_dist_allowed hN hcyc1 hno1 hlt hadj1_e
        rcases hdist with h1 | hN1 | ⟨hlo, hhi⟩
        · exfalso; apply hnot1'_e
          have hfin : ev = ⟨(eu.val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hfin]; exact hcyc1' eu
        · exfalso; apply hnot1'_e
          have hfin : eu = ⟨(ev.val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [show ev.val + 1 = N by omega, Nat.mod_self]; omega)
          rw [hfin]; exact (hcyc1' ev).symm
        · obtain ⟨c1, hc1, hceq⟩ := S.chords_complete hcv eu.isLt ev.isLt hlt hlo hhi
          exact ⟨c1, hc1, Or.inl hceq⟩
      · have hlt' : ev.val < eu.val := by omega
        have hdist := chord_dist_allowed hN hcyc1 hno1 hlt' hadj1_e.symm
        rcases hdist with h1 | hN1 | ⟨hlo, hhi⟩
        · exfalso; apply hnot1'_e
          have hfin : eu = ⟨(ev.val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hfin]; exact (hcyc1' ev).symm
        · exfalso; apply hnot1'_e
          have hfin : ev = ⟨(eu.val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp only; rw [show eu.val + 1 = N by omega, Nat.mod_self]; omega)
          rw [hfin]; exact hcyc1' eu
        · obtain ⟨c1, hc1, hceq⟩ := S.chords_complete hcv ev.isLt eu.isLt hlt' hlo hhi
          exact ⟨c1, hc1, Or.inr hceq⟩
    obtain ⟨c1, hc1, hc1_eq⟩ := hpair_chord
    have hc1_not_in : (S.masks[idx]!).testBit c1 = false := by
      rw [← hmask1']
      cases hbit : (S.maskOf (H'.comap e.symm)).testBit c1
      · rfl
      · exfalso
        obtain ⟨_, hu1, hv1, hadj1'⟩ := (S.maskOf_testBit hcv (H'.comap e.symm) c1).mp hbit
        rcases hc1_eq with heq | heq
        · apply hnot1'_e
          have ha : eu = ⟨(S.chords[c1]!).1, hu1⟩ := Fin.ext (by simp [heq])
          have hb : ev = ⟨(S.chords[c1]!).2, hv1⟩ := Fin.ext (by simp [heq])
          rw [ha, hb]; exact hadj1'
        · apply hnot1'_e
          have ha : ev = ⟨(S.chords[c1]!).1, hu1⟩ := Fin.ext (by simp [heq])
          have hb : eu = ⟨(S.chords[c1]!).2, hv1⟩ := Fin.ext (by simp [heq])
          rw [ha, hb]; exact hadj1'.symm
    have hmask1_eq : S.maskOf H1 = S.masks[idx]! ||| (1 <<< c1) := by
      apply Nat.eq_of_testBit_eq
      intro k
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_or, Bool.or_eq_true, ← hmask1']
      by_cases hkc1 : k = c1
      · subst k
        simp only [testBit_one_shiftLeft_self, or_true, iff_true]
        rw [S.maskOf_testBit hcv H1 c1]
        have hbc1 := S.chords_bounds hcv hc1
        refine ⟨hc1, by omega, by omega, ?_⟩
        rcases hc1_eq with heq | heq
        · rw [show (⟨(S.chords[c1]!).1, by omega⟩ : Fin N) = eu from Fin.ext (by simp [heq]),
              show (⟨(S.chords[c1]!).2, by omega⟩ : Fin N) = ev from Fin.ext (by simp [heq])]
          exact hadj1_e
        · rw [show (⟨(S.chords[c1]!).1, by omega⟩ : Fin N) = ev from Fin.ext (by simp [heq]),
              show (⟨(S.chords[c1]!).2, by omega⟩ : Fin N) = eu from Fin.ext (by simp [heq])]
          exact hadj1_e.symm
      · have hbit_false : (1 <<< c1).testBit k = false := by
          rw [Nat.testBit_shiftLeft]
          by_cases hle : c1 ≤ k
          · simp only [hle, decide_true, Bool.true_and]
            cases hsub : (1 : Nat).testBit (k - c1)
            · rfl
            · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hsub; omega
          · simp [hle]
        rw [hbit_false, Bool.false_eq_true, or_false]
        rw [S.maskOf_testBit hcv H1 k, S.maskOf_testBit hcv (H'.comap e.symm) k]
        constructor
        · rintro ⟨hk, hu_k, hv_k, hadj_k⟩
          refine ⟨hk, hu_k, hv_k, hadj_k, ?_⟩
          have hbk := S.chords_bounds hcv hk
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have he1 : (⟨(S.chords[k]!).1, hu_k⟩ : Fin N) = eu := by
              rw [← e.apply_symm_apply ⟨(S.chords[k]!).1, hu_k⟩]; exact congrArg e (Fin.ext h1)
            have he2 : (⟨(S.chords[k]!).2, hv_k⟩ : Fin N) = ev := by
              rw [← e.apply_symm_apply ⟨(S.chords[k]!).2, hv_k⟩]; exact congrArg e (Fin.ext h2)
            rcases hc1_eq with hceq | hceq
            · exact hkc1 (S.chords_inj hcv hk hc1 (Prod.ext (by rw [hceq]; exact congrArg Fin.val he1) (by rw [hceq]; exact congrArg Fin.val he2)))
            · have : eu.val < ev.val := by rw [← congrArg Fin.val he1, ← congrArg Fin.val he2]; exact hbk.1
              have : ev.val < eu.val := by have := S.chords_bounds hcv hc1; rw [hceq] at this; exact this.1
              omega
          · have he1 : (⟨(S.chords[k]!).1, hu_k⟩ : Fin N) = ev := by
              rw [← e.apply_symm_apply ⟨(S.chords[k]!).1, hu_k⟩]; exact congrArg e (Fin.ext h1)
            have he2 : (⟨(S.chords[k]!).2, hv_k⟩ : Fin N) = eu := by
              rw [← e.apply_symm_apply ⟨(S.chords[k]!).2, hv_k⟩]; exact congrArg e (Fin.ext h2)
            rcases hc1_eq with hceq | hceq
            · have : ev.val < eu.val := by rw [← congrArg Fin.val he1, ← congrArg Fin.val he2]; exact hbk.1
              have : eu.val < ev.val := by have := S.chords_bounds hcv hc1; rw [hceq] at this; exact this.1
              omega
            · exact hkc1 (S.chords_inj hcv hk hc1 (Prod.ext (by rw [hceq]; exact congrArg Fin.val he1) (by rw [hceq]; exact congrArg Fin.val he2)))
        · rintro ⟨hk, hu_k, hv_k, hadj_k⟩
          exact ⟨hk, hu_k, hv_k, hadj_k.1⟩
    -- Inspect transition `(kind, a, b) = S.trans[idx]![c1]!` from `checkAllEntries`
    have hent_idx := hall_ent idx hidx
    unfold checkEntry at hent_idx
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hent_idx
    have htr := hent_idx.2 c1 hc1
    rw [hc1_not_in, if_neg Bool.false_ne_true] at htr
    set t := (S.trans[idx]!)[c1]!
    rcases t with ⟨kind, a, b⟩
    by_cases hk1 : kind = 1
    · exfalso
      simp only [hk1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htr
      obtain ⟨⟨ha9, haN⟩, hpath⟩ := htr
      have hadj_snd : ∀ x y : Fin N, (S.adjNat S.masks[idx]!).testBit (N * x.val + y.val) = true → H1.Adj x y := by
        intro x y hbit
        rw [← hmask1'] at hbit
        exact hH'le (S.adjNat_testBit_sound hcv hcyc1' x y hbit)
      obtain ⟨hu1, L, hP, hlen, hhd, hlast⟩ := checkPathN_sound hadj_snd hpath
      have hbc1 := S.chords_bounds hcv hc1
      have hclose : H1.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
        have hlen_idx : L.length - 1 = a - 1 := by omega
        have hl_eq : L[L.length - 1]'(by omega) = ⟨(S.chords[c1]!).2, by omega⟩ :=
          Fin.ext (by simpa [hlen_idx] using hlast)
        rw [hl_eq, hhd]
        have hbit_c1 : (S.maskOf H1).testBit c1 = true := by rw [hmask1_eq]; exact testBit_or_one_shiftLeft_self _ _
        obtain ⟨_, hu', hv', hadj_c1⟩ := (S.maskOf_testBit hcv H1 c1).mp hbit_c1
        exact hadj_c1.symm
      exact hno1 a ha9 haN (cycleGraph_of_simplePath_and_edge hP (by omega) (by omega) hclose)
    · by_cases hk2 : kind = 2
      · simp [hk2] at htr
        obtain ⟨⟨ha_lt, hb_lt⟩, happly⟩ := htr
        set r2 := (S.dParams[b]!).1
        set fl2 := (S.dParams[b]!).2
        set e2 := dPerm N (by omega) r2 fl2
        refine ⟨a, ha_lt, e.trans e2, ?_, ?_⟩
        · have hcomap : H.comap (e.trans e2).symm = H1.comap e2.symm := rfl
          rw [hcomap, ← S.applyD_maskOf hcv hdm H1 hb_lt, hmask1_eq, happly]
        · have hcomap : H.comap (e.trans e2).symm = H1.comap e2.symm := rfl
          rw [hcomap]
          exact dPerm_preserves_cycle (by omega) r2 fl2 hcyc1
      · simp [hk1, hk2] at htr

/-- Helper: every 3-element subset `{a, b, c}` (`a < b < c < N`) has its bitmask in `allTripleMasks`. -/
lemma mem_allTripleMasks {a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a < b) (hbc : b < c) :
    ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) ∈ S.allTripleMasks := by
  unfold allTripleMasks
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  rw [if_neg (by omega), List.mem_filterMap]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  rw [if_neg (by omega)]

lemma checkTriplesLockstep_mem {adj : Nat} :
    ∀ {sms : List Nat} {wits : List (Nat × Nat × Nat)},
      S.checkTriplesLockstep adj sms wits = true →
      ∀ sm ∈ sms, ∃ L pw, S.checkTripleWit adj sm L pw = true := by
  intro sms
  induction sms with
  | nil => intro _ _ sm h; cases h
  | cons s rest ih =>
    intro wits hchk sm hmem
    cases wits with
    | nil => simp [checkTriplesLockstep] at hchk
    | cons w wrest =>
      rcases w with ⟨s', L, pw⟩
      simp only [checkTriplesLockstep, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨L, pw, hchk.1.2⟩
      · exact ih hchk.2 sm hrest

/-- **Main Generic Chord Table Theorem:** Proves BOTH `e(H) ≤ maxE` AND that whenever `e(H) > tripleLim`,
    every 3-element subset `T ⊆ Fin N` contains two distinct vertices connected by a simple path
    of length `L - 2` (`9 ≤ L < N`). -/
theorem chord_table_sound (hcv : S.chordsValid = true) (hdm : S.dMapValid = true)
    (hent : S.checkAllEntries = true) (htrip : S.checkAllTriples = true)
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin N, H.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by have := S.hN; omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H)) :
    H.edgeFinset.card ≤ maxE ∧
    (tripleLim < H.edgeFinset.card →
      ∀ T : Finset (Fin N), T.card = 3 →
        ∃ L : ℕ, 9 ≤ L ∧ L < N ∧ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ HasSimplePathOfLen H (L - 2) u v) := by
  have hN := S.hN
  have hmaxE := S.hmaxE
  have htripLim := S.htripLim
  obtain ⟨idx, hidx, e, hmask_eq, hcyc1⟩ :=
    S.canonical_classification hcv hdm hent (S.popc (S.maskOf H)) H hcyc hno rfl
  let H1 := H.comap e.symm
  let _ : DecidableRel H1.Adj := inferInstance
  have hno1 : ∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H1) := fun k hk9 hkN hsub =>
    hno k hk9 hkN ((isContained_of_iso (pushGraphIso H e)).mp hsub)
  have hcard_eq : H.edgeFinset.card = N + S.popc S.masks[idx]! := by
    rw [← edgeFinset_card_of_iso (pushGraphIso H e), S.edgeFinset_card_eq hcv hcyc1 hno1, hmask_eq]
  have hent' := hent
  simp only [checkAllEntries, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hent'
  have hpop_le : S.popc S.masks[idx]! ≤ maxE - N := by
    have := hent'.2 idx hidx
    unfold checkEntry at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  constructor
  · omega
  · intro hgt T hT3
    -- Map `T` to `T1 = T.image e` on `H1`
    let T1 : Finset (Fin N) := T.image e
    have hT1_card : T1.card = 3 := by rw [Finset.card_image_of_injective T e.injective, hT3]
    obtain ⟨x, y, z, hxy, hxz, hyz, hT1eq⟩ := Finset.card_eq_three.mp hT1_card
    -- Sort `x.val, y.val, z.val` cleanly into `a < b < c`
    have hsort : ∃ a b c : Fin N, a.val < b.val ∧ b.val < c.val ∧ ({a, b, c} : Finset (Fin N)) = T1 := by
      have h1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have h2 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
      have h3 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
      rcases lt_or_gt_of_ne h1 with hxy' | hyx'
      · rcases lt_or_gt_of_ne h3 with hyz' | hzy'
        · exact ⟨x, y, z, hxy', hyz', hT1eq.symm⟩
        · rcases lt_or_gt_of_ne h2 with hxz' | hzx'
          · exact ⟨x, z, y, hxz', hzy', by rw [hT1eq]; ext w; simp; tauto⟩
          · exact ⟨z, x, y, hzx', hxy', by rw [hT1eq]; ext w; simp; tauto⟩
      · rcases lt_or_gt_of_ne h2 with hxz' | hzx'
        · exact ⟨y, x, z, hyx', hxz', by rw [hT1eq]; ext w; simp; tauto⟩
        · rcases lt_or_gt_of_ne h3 with hyz' | hzy'
          · exact ⟨y, z, x, hyz', hzx', by rw [hT1eq]; ext w; simp; tauto⟩
          · exact ⟨z, y, x, hzy', hyx', by rw [hT1eq]; ext w; simp; tauto⟩
    obtain ⟨a, b, c, hab, hbc, habc_eq⟩ := hsort
    -- Find `pos` with `S.topIdxs[pos]! = idx`
    simp only [checkAllTriples, checkTopCoverage, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at htrip
    have hcov := htrip.1 idx hidx
    have hpop_gt : ¬ (S.popc S.masks[idx]! ≤ tripleLim - N) := by omega
    rw [if_neg (by simpa using hpop_gt), List.any_eq_true] at hcov
    obtain ⟨pos, hpos_mem, hpos_eq⟩ := hcov
    have hpos_lt : pos < S.topIdxs.size := List.mem_range.mp hpos_mem
    have hidx_eq : S.topIdxs[pos]! = idx := beq_iff_eq.mp hpos_eq
    have hlock := htrip.2 pos hpos_lt
    unfold checkTriplesFor at hlock
    rw [hidx_eq] at hlock
    set sm := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
    have hsm_mem : sm ∈ S.allTripleMasks := S.mem_allTripleMasks a.isLt b.isLt c.isLt hab hbc
    obtain ⟨L, pw, hwit⟩ := S.checkTriplesLockstep_mem hlock sm hsm_mem
    unfold checkTripleWit at hwit
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwit
    obtain ⟨⟨⟨⟨⟨hL9, hLN⟩, hne_ends⟩, hbit0⟩, hbitEnd⟩, hpath⟩ := hwit
    have hadj_snd : ∀ x y : Fin N, (S.adjNat S.masks[idx]!).testBit (N * x.val + y.val) = true → H1.Adj x y := by
      intro x y hbit
      rw [← hmask_eq] at hbit
      exact S.adjNat_testBit_sound hcv hcyc1 x y hbit
    obtain ⟨hu0_lt, P, hP, hPlen, hP0, hPend⟩ := checkPathN_sound hadj_snd hpath
    have hmem_of_sm : ∀ w : Fin N, sm.testBit w.val = true → w ∈ T1 := by
      intro w hw
      simp only [sm, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      rw [← habc_eq]
      rcases hw with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · have : w = a := Fin.ext (by omega); simp [this]
      · have : w = b := Fin.ext (by omega); simp [this]
      · have : w = c := Fin.ext (by omega); simp [this]
    set u1 : Fin N := ⟨pw &&& 15, hu0_lt⟩
    set v1 : Fin N := P[L - 2]'(by omega)
    have hu1_mem : u1 ∈ T1 := hmem_of_sm u1 hbit0
    have hv1_mem : v1 ∈ T1 := hmem_of_sm v1 (by simpa [v1, hPend] using hbitEnd)
    have huv1_ne : u1 ≠ v1 := by
      intro h; apply hne_ends
      have hv := congrArg Fin.val h
      dsimp [u1, v1] at hv
      rw [hPend] at hv; exact hv
    have hp1 : HasSimplePathOfLen H1 (L - 2) u1 v1 := ⟨P, hP, hPlen, hP0, rfl⟩
    have hpH : HasSimplePathOfLen H (L - 2) (e.symm u1) (e.symm v1) :=
      hasSimplePathOfLen_of_iso (pushGraphIso H e) hp1
    have hu_mem : e.symm u1 ∈ T := by
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hu1_mem
      rw [← hte, e.symm_apply_apply]; exact ht
    have hv_mem : e.symm v1 ∈ T := by
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hv1_mem
      rw [← hte, e.symm_apply_apply]; exact ht
    exact ⟨L, hL9, hLN, e.symm u1, hu_mem, e.symm v1, hv_mem, fun h => huv1_ne (e.symm.injective h), hpH⟩

end ChordSpec

/-! ## Instantiate `Chord11`, `Chord12`, `Chord13`, `Chord14` -/

def spec11 : ChordSpec 11 22 17 16 where
  hN := by omega
  hmaxE := by omega
  htripLim := by omega
  chords := R3C9ChordCert.Chord11.chords
  dParams := R3C9ChordCert.Chord11.dParams
  dChordMap := R3C9ChordCert.Chord11.dChordMap
  masks := R3C9ChordCert.Chord11.masks
  trans := R3C9ChordCert.Chord11.trans
  topIdxs := R3C9ChordCert.Chord11.topIdxs
  topTripleWits := R3C9ChordCert.Chord11.topTripleWits

def spec12 : ChordSpec 12 18 17 15 where
  hN := by omega
  hmaxE := by omega
  htripLim := by omega
  chords := R3C9ChordCert.Chord12.chords
  dParams := R3C9ChordCert.Chord12.dParams
  dChordMap := R3C9ChordCert.Chord12.dChordMap
  masks := R3C9ChordCert.Chord12.masks
  trans := R3C9ChordCert.Chord12.trans
  topIdxs := R3C9ChordCert.Chord12.topIdxs
  topTripleWits := R3C9ChordCert.Chord12.topTripleWits

def spec13 : ChordSpec 13 13 16 15 where
  hN := by omega
  hmaxE := by omega
  htripLim := by omega
  chords := R3C9ChordCert.Chord13.chords
  dParams := R3C9ChordCert.Chord13.dParams
  dChordMap := R3C9ChordCert.Chord13.dChordMap
  masks := R3C9ChordCert.Chord13.masks
  trans := R3C9ChordCert.Chord13.trans
  topIdxs := R3C9ChordCert.Chord13.topIdxs
  topTripleWits := R3C9ChordCert.Chord13.topTripleWits

def spec14 : ChordSpec 14 7 16 14 where
  hN := by omega
  hmaxE := by omega
  htripLim := by omega
  chords := R3C9ChordCert.Chord14.chords
  dParams := R3C9ChordCert.Chord14.dParams
  dChordMap := R3C9ChordCert.Chord14.dChordMap
  masks := R3C9ChordCert.Chord14.masks
  trans := R3C9ChordCert.Chord14.trans
  topIdxs := R3C9ChordCert.Chord14.topIdxs
  topTripleWits := R3C9ChordCert.Chord14.topTripleWits

set_option maxHeartbeats 1000000 in
lemma spec11_chordsValid : spec11.chordsValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec11_dMapValid : spec11.dMapValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec12_chordsValid : spec12.chordsValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec12_dMapValid : spec12.dMapValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec13_chordsValid : spec13.chordsValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec13_dMapValid : spec13.dMapValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec14_chordsValid : spec14.chordsValid = true := by decide
set_option maxHeartbeats 1000000 in
lemma spec14_dMapValid : spec14.dMapValid = true := by decide

-- Bridge `Chord{11..14}.checkPathSteps` = `checkPathStepsN {11..14}` so we reuse `entries_verified`/`triples_verified` directly!
lemma chord11_steps_eq (adj : Nat) :
    ∀ rem w cur seen dst, R3C9ChordCert.Chord11.checkPathSteps adj rem w cur seen dst =
      checkPathStepsN 11 adj rem w cur seen dst := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen dst; simp only [R3C9ChordCert.Chord11.checkPathSteps, checkPathStepsN, ih]

lemma chord12_steps_eq (adj : Nat) :
    ∀ rem w cur seen dst, R3C9ChordCert.Chord12.checkPathSteps adj rem w cur seen dst =
      checkPathStepsN 12 adj rem w cur seen dst := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen dst; simp only [R3C9ChordCert.Chord12.checkPathSteps, checkPathStepsN, ih]

lemma chord13_steps_eq (adj : Nat) :
    ∀ rem w cur seen dst, R3C9ChordCert.Chord13.checkPathSteps adj rem w cur seen dst =
      checkPathStepsN 13 adj rem w cur seen dst := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen dst; simp only [R3C9ChordCert.Chord13.checkPathSteps, checkPathStepsN, ih]

lemma chord14_steps_eq (adj : Nat) :
    ∀ rem w cur seen dst, R3C9ChordCert.Chord14.checkPathSteps adj rem w cur seen dst =
      checkPathStepsN 14 adj rem w cur seen dst := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen dst; simp only [R3C9ChordCert.Chord14.checkPathSteps, checkPathStepsN, ih]

lemma chord11_path_eq (adj w e u0 u1 : Nat) :
    R3C9ChordCert.Chord11.checkPath adj w e u0 u1 = checkPathN 11 adj w e u0 u1 := by
  unfold R3C9ChordCert.Chord11.checkPath checkPathN; dsimp only; rw [chord11_steps_eq]

lemma chord12_path_eq (adj w e u0 u1 : Nat) :
    R3C9ChordCert.Chord12.checkPath adj w e u0 u1 = checkPathN 12 adj w e u0 u1 := by
  unfold R3C9ChordCert.Chord12.checkPath checkPathN; dsimp only; rw [chord12_steps_eq]

lemma chord13_path_eq (adj w e u0 u1 : Nat) :
    R3C9ChordCert.Chord13.checkPath adj w e u0 u1 = checkPathN 13 adj w e u0 u1 := by
  unfold R3C9ChordCert.Chord13.checkPath checkPathN; dsimp only; rw [chord13_steps_eq]

lemma chord14_path_eq (adj w e u0 u1 : Nat) :
    R3C9ChordCert.Chord14.checkPath adj w e u0 u1 = checkPathN 14 adj w e u0 u1 := by
  unfold R3C9ChordCert.Chord14.checkPath checkPathN; dsimp only; rw [chord14_steps_eq]

lemma spec11_entry_eq (idx : Nat) : spec11.checkEntry idx = R3C9ChordCert.Chord11.checkEntry idx := by
  unfold ChordSpec.checkEntry R3C9ChordCert.Chord11.checkEntry
  have h1 : spec11.masks = R3C9ChordCert.Chord11.masks := rfl
  have h2 : spec11.trans = R3C9ChordCert.Chord11.trans := rfl
  have h3 : spec11.chords = R3C9ChordCert.Chord11.chords := rfl
  have h4 : spec11.adjNat = R3C9ChordCert.Chord11.adjNat := rfl
  have h5 : spec11.popc = R3C9ChordCert.Chord11.popc := rfl
  have h6 : spec11.applyD = R3C9ChordCert.Chord11.applyD := rfl
  have hsz : R3C9ChordCert.Chord11.masks.size = 59 := rfl
  rw [h1, h2, h3, h4, h5, h6, hsz]
  dsimp only
  congr 1; apply congrArg (List.all (List.range 22)); funext c
  split_ifs <;> simp [chord11_path_eq]

lemma spec11_entries : spec11.checkAllEntries = true := by
  have h := R3C9ChordCert.Chord11.entries_verified
  unfold ChordSpec.checkAllEntries
  have h1 : spec11.masks = R3C9ChordCert.Chord11.masks := rfl
  have hsz : R3C9ChordCert.Chord11.masks.size = 59 := rfl
  rw [h1, hsz]
  have hfn : spec11.checkEntry = R3C9ChordCert.Chord11.checkEntry := funext spec11_entry_eq
  rw [hfn]
  simpa [R3C9ChordCert.Chord11.checkAllEntries] using h

lemma spec11_triples : spec11.checkAllTriples = true := by
  have h := R3C9ChordCert.Chord11.triples_verified
  have hlock : ∀ adj sms wits, spec11.checkTriplesLockstep adj sms wits =
      R3C9ChordCert.Chord11.checkTriplesLockstep adj sms wits := by
    intro adj sms; induction sms with
    | nil => intro wits; cases wits <;> rfl
    | cons s rest ih =>
      intro wits; cases wits with
      | nil => rfl
      | cons w wrest =>
        rcases w with ⟨s', L, pw⟩
        unfold ChordSpec.checkTriplesLockstep R3C9ChordCert.Chord11.checkTriplesLockstep
        unfold ChordSpec.checkTripleWit R3C9ChordCert.Chord11.checkTripleWit
        dsimp only; rw [chord11_path_eq, ih]
  unfold ChordSpec.checkAllTriples
  have hcov : spec11.checkTopCoverage = R3C9ChordCert.Chord11.checkTopCoverage := rfl
  have hsz : spec11.topIdxs.size = 2 := rfl
  have htf : spec11.checkTriplesFor = R3C9ChordCert.Chord11.checkTriplesFor := by
    funext pos; unfold ChordSpec.checkTriplesFor R3C9ChordCert.Chord11.checkTriplesFor
    exact hlock _ _ _
  rw [hcov, hsz, htf]; exact h

lemma spec12_entry_eq (idx : Nat) : spec12.checkEntry idx = R3C9ChordCert.Chord12.checkEntry idx := by
  unfold ChordSpec.checkEntry R3C9ChordCert.Chord12.checkEntry
  have h1 : spec12.masks = R3C9ChordCert.Chord12.masks := rfl
  have h2 : spec12.trans = R3C9ChordCert.Chord12.trans := rfl
  have h3 : spec12.chords = R3C9ChordCert.Chord12.chords := rfl
  have h4 : spec12.adjNat = R3C9ChordCert.Chord12.adjNat := rfl
  have h5 : spec12.popc = R3C9ChordCert.Chord12.popc := rfl
  have h6 : spec12.applyD = R3C9ChordCert.Chord12.applyD := rfl
  have hsz : R3C9ChordCert.Chord12.masks.size = 19 := rfl
  rw [h1, h2, h3, h4, h5, h6, hsz]
  dsimp only
  congr 1; apply congrArg (List.all (List.range 18)); funext c
  split_ifs <;> simp [chord12_path_eq]

lemma spec12_entries : spec12.checkAllEntries = true := by
  have h := R3C9ChordCert.Chord12.entries_verified
  unfold ChordSpec.checkAllEntries
  have h1 : spec12.masks = R3C9ChordCert.Chord12.masks := rfl
  have hsz : R3C9ChordCert.Chord12.masks.size = 19 := rfl
  rw [h1, hsz]
  have hfn : spec12.checkEntry = R3C9ChordCert.Chord12.checkEntry := funext spec12_entry_eq
  rw [hfn]
  simpa [R3C9ChordCert.Chord12.checkAllEntries] using h

lemma spec12_triples : spec12.checkAllTriples = true := by
  have h := R3C9ChordCert.Chord12.triples_verified
  have hlock : ∀ adj sms wits, spec12.checkTriplesLockstep adj sms wits =
      R3C9ChordCert.Chord12.checkTriplesLockstep adj sms wits := by
    intro adj sms; induction sms with
    | nil => intro wits; cases wits <;> rfl
    | cons s rest ih =>
      intro wits; cases wits with
      | nil => rfl
      | cons w wrest =>
        rcases w with ⟨s', L, pw⟩
        unfold ChordSpec.checkTriplesLockstep R3C9ChordCert.Chord12.checkTriplesLockstep
        unfold ChordSpec.checkTripleWit R3C9ChordCert.Chord12.checkTripleWit
        dsimp only; rw [chord12_path_eq, ih]
  unfold ChordSpec.checkAllTriples
  have hcov : spec12.checkTopCoverage = R3C9ChordCert.Chord12.checkTopCoverage := rfl
  have hsz : spec12.topIdxs.size = 4 := rfl
  have htf : spec12.checkTriplesFor = R3C9ChordCert.Chord12.checkTriplesFor := by
    funext pos; unfold ChordSpec.checkTriplesFor R3C9ChordCert.Chord12.checkTriplesFor
    exact hlock _ _ _
  rw [hcov, hsz, htf]; exact h

lemma spec13_entry_eq (idx : Nat) : spec13.checkEntry idx = R3C9ChordCert.Chord13.checkEntry idx := by
  unfold ChordSpec.checkEntry R3C9ChordCert.Chord13.checkEntry
  have h1 : spec13.masks = R3C9ChordCert.Chord13.masks := rfl
  have h2 : spec13.trans = R3C9ChordCert.Chord13.trans := rfl
  have h3 : spec13.chords = R3C9ChordCert.Chord13.chords := rfl
  have h4 : spec13.adjNat = R3C9ChordCert.Chord13.adjNat := rfl
  have h5 : spec13.popc = R3C9ChordCert.Chord13.popc := rfl
  have h6 : spec13.applyD = R3C9ChordCert.Chord13.applyD := rfl
  have hsz : R3C9ChordCert.Chord13.masks.size = 5 := rfl
  rw [h1, h2, h3, h4, h5, h6, hsz]
  dsimp only
  congr 1; apply congrArg (List.all (List.range 13)); funext c
  split_ifs <;> simp [chord13_path_eq]

lemma spec13_entries : spec13.checkAllEntries = true := by
  have h := R3C9ChordCert.Chord13.entries_verified
  unfold ChordSpec.checkAllEntries
  have h1 : spec13.masks = R3C9ChordCert.Chord13.masks := rfl
  have hsz : R3C9ChordCert.Chord13.masks.size = 5 := rfl
  rw [h1, hsz]
  have hfn : spec13.checkEntry = R3C9ChordCert.Chord13.checkEntry := funext spec13_entry_eq
  rw [hfn]
  simpa [R3C9ChordCert.Chord13.checkAllEntries] using h

lemma spec13_triples : spec13.checkAllTriples = true := by
  have h := R3C9ChordCert.Chord13.triples_verified
  have hlock : ∀ adj sms wits, spec13.checkTriplesLockstep adj sms wits =
      R3C9ChordCert.Chord13.checkTriplesLockstep adj sms wits := by
    intro adj sms; induction sms with
    | nil => intro wits; cases wits <;> rfl
    | cons s rest ih =>
      intro wits; cases wits with
      | nil => rfl
      | cons w wrest =>
        rcases w with ⟨s', L, pw⟩
        unfold ChordSpec.checkTriplesLockstep R3C9ChordCert.Chord13.checkTriplesLockstep
        unfold ChordSpec.checkTripleWit R3C9ChordCert.Chord13.checkTripleWit
        dsimp only; rw [chord13_path_eq, ih]
  unfold ChordSpec.checkAllTriples
  have hcov : spec13.checkTopCoverage = R3C9ChordCert.Chord13.checkTopCoverage := rfl
  have hsz : spec13.topIdxs.size = 1 := rfl
  have htf : spec13.checkTriplesFor = R3C9ChordCert.Chord13.checkTriplesFor := by
    funext pos; unfold ChordSpec.checkTriplesFor R3C9ChordCert.Chord13.checkTriplesFor
    exact hlock _ _ _
  rw [hcov, hsz, htf]; exact h

lemma spec14_entry_eq (idx : Nat) : spec14.checkEntry idx = R3C9ChordCert.Chord14.checkEntry idx := by
  unfold ChordSpec.checkEntry R3C9ChordCert.Chord14.checkEntry
  have h1 : spec14.masks = R3C9ChordCert.Chord14.masks := rfl
  have h2 : spec14.trans = R3C9ChordCert.Chord14.trans := rfl
  have h3 : spec14.chords = R3C9ChordCert.Chord14.chords := rfl
  have h4 : spec14.adjNat = R3C9ChordCert.Chord14.adjNat := rfl
  have h5 : spec14.popc = R3C9ChordCert.Chord14.popc := rfl
  have h6 : spec14.applyD = R3C9ChordCert.Chord14.applyD := rfl
  have hsz : R3C9ChordCert.Chord14.masks.size = 3 := rfl
  rw [h1, h2, h3, h4, h5, h6, hsz]
  dsimp only
  congr 1; apply congrArg (List.all (List.range 7)); funext c
  split_ifs <;> simp [chord14_path_eq]

lemma spec14_entries : spec14.checkAllEntries = true := by
  have h := R3C9ChordCert.Chord14.entries_verified
  unfold ChordSpec.checkAllEntries
  have h1 : spec14.masks = R3C9ChordCert.Chord14.masks := rfl
  have hsz : R3C9ChordCert.Chord14.masks.size = 3 := rfl
  rw [h1, hsz]
  have hfn : spec14.checkEntry = R3C9ChordCert.Chord14.checkEntry := funext spec14_entry_eq
  rw [hfn]
  simpa [R3C9ChordCert.Chord14.checkAllEntries] using h

lemma spec14_triples : spec14.checkAllTriples = true := by
  have h := R3C9ChordCert.Chord14.triples_verified
  have hlock : ∀ adj sms wits, spec14.checkTriplesLockstep adj sms wits =
      R3C9ChordCert.Chord14.checkTriplesLockstep adj sms wits := by
    intro adj sms; induction sms with
    | nil => intro wits; cases wits <;> rfl
    | cons s rest ih =>
      intro wits; cases wits with
      | nil => rfl
      | cons w wrest =>
        rcases w with ⟨s', L, pw⟩
        unfold ChordSpec.checkTriplesLockstep R3C9ChordCert.Chord14.checkTriplesLockstep
        unfold ChordSpec.checkTripleWit R3C9ChordCert.Chord14.checkTripleWit
        dsimp only; rw [chord14_path_eq, ih]
  unfold ChordSpec.checkAllTriples
  have hcov : spec14.checkTopCoverage = R3C9ChordCert.Chord14.checkTopCoverage := rfl
  have hsz : spec14.topIdxs.size = 2 := rfl
  have htf : spec14.checkTriplesFor = R3C9ChordCert.Chord14.checkTriplesFor := by
    funext pos; unfold ChordSpec.checkTriplesFor R3C9ChordCert.Chord14.checkTriplesFor
    exact hlock _ _ _
  rw [hcov, hsz, htf]; exact h

/-! ## Exported Soundness Theorems for Certificate 8.1 (`C_{11}`–`C_{14}`) -/

theorem chord_table_11 {H : SimpleGraph (Fin 11)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 11, H.Adj i ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < 11 → ¬ (cycleGraph k ⊑ H)) :
    H.edgeFinset.card ≤ 17 ∧
    (16 < H.edgeFinset.card →
      ∀ T : Finset (Fin 11), T.card = 3 →
        ∃ L : ℕ, 9 ≤ L ∧ L < 11 ∧ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ HasSimplePathOfLen H (L - 2) u v) :=
  spec11.chord_table_sound spec11_chordsValid spec11_dMapValid spec11_entries spec11_triples hcyc hno

theorem chord_table_12 {H : SimpleGraph (Fin 12)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 12, H.Adj i ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < 12 → ¬ (cycleGraph k ⊑ H)) :
    H.edgeFinset.card ≤ 17 ∧
    (15 < H.edgeFinset.card →
      ∀ T : Finset (Fin 12), T.card = 3 →
        ∃ L : ℕ, 9 ≤ L ∧ L < 12 ∧ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ HasSimplePathOfLen H (L - 2) u v) :=
  spec12.chord_table_sound spec12_chordsValid spec12_dMapValid spec12_entries spec12_triples hcyc hno

theorem chord_table_13 {H : SimpleGraph (Fin 13)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 13, H.Adj i ⟨(i.val + 1) % 13, Nat.mod_lt _ (by omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < 13 → ¬ (cycleGraph k ⊑ H)) :
    H.edgeFinset.card ≤ 16 ∧
    (15 < H.edgeFinset.card →
      ∀ T : Finset (Fin 13), T.card = 3 →
        ∃ L : ℕ, 9 ≤ L ∧ L < 13 ∧ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ HasSimplePathOfLen H (L - 2) u v) :=
  spec13.chord_table_sound spec13_chordsValid spec13_dMapValid spec13_entries spec13_triples hcyc hno

theorem chord_table_14 {H : SimpleGraph (Fin 14)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 14, H.Adj i ⟨(i.val + 1) % 14, Nat.mod_lt _ (by omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < 14 → ¬ (cycleGraph k ⊑ H)) :
    H.edgeFinset.card ≤ 16 ∧
    (14 < H.edgeFinset.card →
      ∀ T : Finset (Fin 14), T.card = 3 →
        ∃ L : ℕ, 9 ≤ L ∧ L < 14 ∧ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ HasSimplePathOfLen H (L - 2) u v) :=
  spec14.chord_table_sound spec14_chordsValid spec14_dMapValid spec14_entries spec14_triples hcyc hno


end R3C9ChordBridge
