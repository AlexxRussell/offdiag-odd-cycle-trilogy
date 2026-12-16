module

public import Mathlib
public import OffDiagTrilogy.CertSoundnessBase
public import OffDiagTrilogy.ChordTableBridge
public import OffDiagTrilogy.C10CertCommon
public import OffDiagTrilogy.C10CertAll

@[expose] public section

/-!
# Soundness Bridge for Certificate 8.3 (All `2,364` `C_9`-Free `C_{10}` Graphs & Certificates A–E)

Converts the `558`-node pure-`[propext]` `by decide` certificates (`C10CertCommon` + `C10CertPart0..4`
+ `C10CertAll`) into the exact `SimpleGraph (Fin 10)` classification theorem `c10_certificates_AE`
with **ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`**.
-/

namespace R3C9C10Bridge

open SimpleGraph R3C9CertBase R3C9ChordBridge R3C9C10Cert

/-! ## 1. Mathematical Definitions for `C_{10}` Certificates A–E -/

def EvenPart : Finset (Fin 10) := Finset.univ.filter (fun i => i.val % 2 = 0)
def OddPart  : Finset (Fin 10) := Finset.univ.filter (fun i => i.val % 2 = 1)

def IsPureMask (S : Finset (Fin 10)) : Prop := S ⊆ EvenPart ∨ S ⊆ OddPart

def IsStep3Free (S : Finset (Fin 10)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (u.val + 10 - v.val) % 10 ≠ 3

/-- A bipartite `C_{10}` supergraph is *regular for expansion* if every same-parity distinct pair
    has simple paths of lengths `4` and `6`, and every opposite-parity pair has simple paths of
    lengths `5` and `7`. -/
def IsRegularForExpansion (H : SimpleGraph (Fin 10)) : Prop :=
  (∀ u v : Fin 10, H.Adj u v → u.val % 2 ≠ v.val % 2) ∧
  (∀ u v : Fin 10, u ≠ v → u.val % 2 = v.val % 2 →
    HasSimplePathOfLen H 4 u v ∧ HasSimplePathOfLen H 6 u v) ∧
  (∀ u v : Fin 10, u.val % 2 ≠ v.val % 2 →
    HasSimplePathOfLen H 5 u v ∧ HasSimplePathOfLen H 7 u v)

/-- A simple path of `8` edges in `H` from `u` to `v` avoiding vertex `vOm`. -/
def HasPath8Omitting (H : SimpleGraph (Fin 10)) (u v vOm : Fin 10) : Prop :=
  ∃ L : List (Fin 10), IsSimplePath H L ∧ ∃ hlen : L.length = 9,
    (∀ w ∈ L, w ≠ vOm) ∧ L[0]'(by omega) = u ∧ L[8]'(by omega) = v

/-- Admissibility of an external attachment mask `S ⊆ Fin 10` on a max-edge `C_{10}` graph `H`. -/
def IsAdmissibleMask (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj] (S : Finset (Fin 10)) : Prop :=
  IsStep3Free S ∧
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ HasSimplePathOfLen H 7 u v) ∧
  (∀ vOm : Fin 10, H.degree vOm < S.card - (if vOm ∈ S then 1 else 0) →
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ HasPath8Omitting H u v vOm)

/-- Two external masks `S, T` are compatible on `H` iff adjoining two external vertices with
    neighborhoods `S` and `T` creates no `C_9`. -/
def IsCompatible (H : SimpleGraph (Fin 10)) (S T : Finset (Fin 10)) : Prop :=
  ¬ (cycleGraph 9 ⊑ adjoinTwo H S T)

/-- Certificates A–E for an exceptional (non-regular) `C_9`-free `C_{10}` supergraph `H`. -/
structure ExceptionalCertsAE (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj] : Prop where
  /-- Cert A: at most `19` edges. -/
  certA : H.edgeFinset.card ≤ 19
  /-- Cert B: no mixed admissible 4-mask is compatible with any admissible 3-mask. -/
  certB : ∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 4 → ¬ IsPureMask S →
    ∀ T : Finset (Fin 10), IsAdmissibleMask H T → T.card = 3 → ¬ IsCompatible H S T
  /-- Cert C: pure admissible 4-mask structure. -/
  certC : ∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 4 → IsPureMask S →
    let P_same := if S ⊆ EvenPart then EvenPart else OddPart
    let P_opp  := if S ⊆ EvenPart then OddPart else EvenPart
    (∀ S' : Finset (Fin 10), IsAdmissibleMask H S' → S'.card = 4 → S' = S) ∧
    (∀ T : Finset (Fin 10), IsAdmissibleMask H T → T.card = 3 → IsCompatible H S T → T ⊆ P_same) ∧
    (∀ u ∈ P_opp, ∀ v ∈ P_opp, ¬ H.Adj u v) ∧
    ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card = 2 ∧
    3 ≤ (Finset.univ.filter (fun v : Fin 10 => v ∉ S ∧ ∀ u ∈ S, H.Adj v u)).card
  /-- Cert D1: for `e(H) ≥ 16`, no mixed admissible 3-mask is compatible with any admissible 3-mask. -/
  certD1 : 16 ≤ H.edgeFinset.card →
    ∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 3 → ¬ IsPureMask S →
    ∀ T : Finset (Fin 10), IsAdmissibleMask H T → T.card = 3 → ¬ IsCompatible H S T
  /-- Cert D2: if a mixed admissible 3-mask `S` is compatible with some pure admissible 3-mask,
      then every pair `X, Y` in `{S} ∪ compat3(S)` has vertices at cyclic distance `2`. -/
  certD2 : ∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 3 → ¬ IsPureMask S →
    (∃ T0 : Finset (Fin 10), IsAdmissibleMask H T0 ∧ T0.card = 3 ∧ IsPureMask T0 ∧ IsCompatible H S T0) →
    ∀ X Y : Finset (Fin 10),
      (X = S ∨ (IsAdmissibleMask H X ∧ X.card = 3 ∧ IsCompatible H S X)) →
      (Y = S ∨ (IsAdmissibleMask H Y ∧ Y.card = 3 ∧ IsCompatible H S Y)) →
      ∃ i : Fin 10, i ∈ X ∧
        (⟨(i.val + 2) % 10, Nat.mod_lt _ (by omega)⟩ ∈ Y ∨
         ⟨(i.val + 8) % 10, Nat.mod_lt _ (by omega)⟩ ∈ Y)
  /-- Cert E1: two-sided pure admissible 3-masks force independent `I0 ⊆ EvenPart, I1 ⊆ OddPart` with `|I0|+|I1| ≥ 8`. -/
  certE1 :
    (∃ L : Finset (Fin 10), IsAdmissibleMask H L ∧ L.card = 3 ∧ L ⊆ EvenPart) →
    (∃ M : Finset (Fin 10), IsAdmissibleMask H M ∧ M.card = 3 ∧ M ⊆ OddPart) →
    ∃ I0 I1 : Finset (Fin 10),
      I0 ⊆ EvenPart ∧ I1 ⊆ OddPart ∧
      (∀ u ∈ I0, ∀ v ∈ I0, ¬ H.Adj u v) ∧
      (∀ u ∈ I1, ∀ v ∈ I1, ¬ H.Adj u v) ∧
      8 ≤ I0.card + I1.card
  /-- Cert E2: two-sided pure admissible 3-masks at `e(H) ≥ 17`: every pure admissible 2-mask has a 6-edge path,
      no mixed admissible 2-mask exists for `e(H) ≥ 18`, and at `e(H) = 17` at most one antipodal pair exists. -/
  certE2 :
    (∃ L : Finset (Fin 10), IsAdmissibleMask H L ∧ L.card = 3 ∧ L ⊆ EvenPart) →
    (∃ M : Finset (Fin 10), IsAdmissibleMask H M ∧ M.card = 3 ∧ M ⊆ OddPart) →
    17 ≤ H.edgeFinset.card →
    (∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 2 → IsPureMask S →
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ HasSimplePathOfLen H 6 u v) ∧
    (18 ≤ H.edgeFinset.card → ∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 2 → IsPureMask S) ∧
    (∀ S1 S2 : Finset (Fin 10),
      IsAdmissibleMask H S1 → S1.card = 2 → ¬ IsPureMask S1 →
      IsAdmissibleMask H S2 → S2.card = 2 → ¬ IsPureMask S2 → S1 = S2) ∧
    (∀ S : Finset (Fin 10), IsAdmissibleMask H S → S.card = 2 → ¬ IsPureMask S →
      ∃ i : Fin 5, S = {⟨i.val, by omega⟩, ⟨i.val + 5, by omega⟩})

/-! ## 2. Fast Finite `by decide` Structural Checks for `C10CertCommon` Tables -/

def chordsArr : Array (Nat × Nat) := chords.toArray
def dParamsArr : Array (Nat × Bool) := dParams.toArray

def chords10ValidBool : Bool :=
  (chords.length == 25) &&
  (List.range 25).all (fun k =>
    let (u, v) := chordsArr[k]!
    u < v && v < 10 && 3 <= v - u && v - u <= 7 &&
    (evenMask.testBit k == ((v - u) % 2 == 0))) &&
  (List.range 25).all (fun k1 =>
    (List.range 25).all (fun k2 =>
      k1 == k2 || chordsArr[k1]! != chordsArr[k2]!)) &&
  (List.range 10).all (fun u =>
    (List.range 10).all (fun v =>
      if u < v && 3 <= v - u && v - u <= 7 then
        (List.range 25).any (fun k => chordsArr[k]! == (u, v))
      else true)) &&
  (evenMask < 2 ^ 25)

def dMap10ValidBool : Bool :=
  (dParams.length == 20) &&
  (List.range 20).all (fun d =>
    let (r, flip) := dParamsArr[d]!
    let mp := (lookupDMap d).toArray
    (mp.size == 25) &&
    (List.range 25).all (fun k =>
      let j := mp[k]!
      let (u, v) := chordsArr[k]!
      let (u', v') := chordsArr[j]!
      let u2 := dPermVal 10 r flip u
      let v2 := dPermVal 10 r flip v
      j < 25 && ((u2 == u' && v2 == v') || (u2 == v' && v2 == u'))) &&
    (List.range 25).all (fun k1 =>
      (List.range 25).all (fun k2 =>
        k1 == k2 || mp[k1]! != mp[k2]!)))

def singleEvenOrbitBool : Bool :=
  (List.range 25).all (fun k =>
    if evenMask.testBit k then
      (List.range 20).any (fun d => applyD (1 <<< k) d == lookupExc 58)
    else true)

def isStep3FreeMask (sm : Nat) : Bool :=
  (List.range 10).all (fun u =>
    if sm.testBit u then
      (List.range 10).all (fun v => if sm.testBit v then (u + 10 - v) % 10 != 3 else true)
    else true)

def s3ListsValidBool : Bool :=
  (s3_4.length == 25) && (s3_3.length == 50) && (s3_2.length == 35) &&
  (List.range 25).all (fun i => lookupS34_3 i == s3_4.toArray[i]!) &&
  (List.range 50).all (fun i => lookupS34_3 (25 + i) == s3_3.toArray[i]! && lookupS33 i == s3_3.toArray[i]!) &&
  (List.range 20).all (fun i => lookupMinReg i == minRegMasks[i]!) &&
  (List.range 1024).all (fun sm =>
    if isStep3FreeMask sm then
      let c := popc10 sm
      if c == 4 then s3_4.any (· == sm)
      else if c == 3 then s3_3.any (· == sm)
      else if c == 2 then s3_2.any (· == sm)
      else true
    else true) &&
  s3_4.all (fun sm => sm < 1024 && popc10 sm == 4 && isStep3FreeMask sm) &&
  s3_3.all (fun sm => sm < 1024 && popc10 sm == 3 && isStep3FreeMask sm) &&
  s3_2.all (fun sm => sm < 1024 && popc10 sm == 2 && isStep3FreeMask sm) &&
  (List.range 10).all (fun i => P0.testBit i == (i % 2 == 0) && P1.testBit i == (i % 2 == 1)) &&
  (P0 < 1024) && (P1 < 1024)

set_option maxHeartbeats 1000000 in
lemma chords10_valid : chords10ValidBool = true := by decide
set_option maxHeartbeats 1000000 in
lemma dMap10_valid : dMap10ValidBool = true := by decide
set_option maxHeartbeats 1000000 in
lemma singleEvenOrbit_valid : singleEvenOrbitBool = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma s3Lists_valid : s3ListsValidBool = true := by decide

/-! ## 3. Bridge Checkers in `C10CertCommon` to `CertSoundnessBase` -/

lemma c10_pathSteps_eq (adj : Nat) :
    ∀ rem w cur seen dst, R3C9C10Cert.checkPathSteps adj rem w cur seen dst =
      checkPathStepsN 10 adj rem w cur seen dst := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen dst; simp only [R3C9C10Cert.checkPathSteps, checkPathStepsN, ih]

lemma c10_path_eq (adj w e u0 u1 : Nat) :
    R3C9C10Cert.checkPath adj w e u0 u1 = checkPathN 10 adj w e u0 u1 := by
  unfold R3C9C10Cert.checkPath checkPathN; dsimp only; rw [c10_pathSteps_eq]

lemma c10_path8OmitSteps_eq (adj : Nat) :
    ∀ rem w cur seen dst vOm, R3C9C10Cert.checkPath8OmitSteps adj rem w cur seen dst vOm =
      checkPath8OmitStepsN adj rem w cur seen dst vOm := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen dst vOm; simp only [R3C9C10Cert.checkPath8OmitSteps, checkPath8OmitStepsN, ih]

lemma c10_path8Omit_eq (adj w u0 u1 vOm : Nat) :
    R3C9C10Cert.checkPath8Omit adj w u0 u1 vOm = checkPath8OmitN adj w u0 u1 vOm := by
  unfold R3C9C10Cert.checkPath8Omit checkPath8OmitN; dsimp only; rw [c10_path8OmitSteps_eq]

lemma c10_compatSteps_eq (adj smS smT v0 : Nat) :
    ∀ rem w cur seen, R3C9C10Cert.checkCompatSteps adj smS smT v0 rem w cur seen =
      checkCompatStepsN adj smS smT v0 rem w cur seen := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ rem ih => intro w cur seen; simp only [R3C9C10Cert.checkCompatSteps, checkCompatStepsN, edge12, edge12N, ih]

lemma c10_compatC9_eq (adj smS smT w : Nat) :
    R3C9C10Cert.checkCompatC9 adj smS smT w = checkCompatC9N adj smS smT w := by
  unfold R3C9C10Cert.checkCompatC9 checkCompatC9N; dsimp only; rw [c10_compatSteps_eq]

/-! ## 4. Bitmask Representation of `SimpleGraph (Fin 10)` and `Finset (Fin 10)` -/

lemma chordsArr_bounds {k : ℕ} (hk : k < 25) :
    (chordsArr[k]!).1 < (chordsArr[k]!).2 ∧ (chordsArr[k]!).2 < 10 ∧
    3 ≤ (chordsArr[k]!).2 - (chordsArr[k]!).1 ∧ (chordsArr[k]!).2 - (chordsArr[k]!).1 ≤ 7 ∧
    (evenMask.testBit k = true ↔ ((chordsArr[k]!).2 - (chordsArr[k]!).1) % 2 = 0) := by
  have h := chords10_valid
  simp only [chords10ValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  have hk_ok := h.1.1.1.2 k hk
  refine ⟨hk_ok.1.1.1.1, hk_ok.1.1.1.2, hk_ok.1.1.2, hk_ok.1.2, ?_⟩
  rw [hk_ok.2]; simp

lemma chordsArr_inj {k1 k2 : ℕ} (hk1 : k1 < 25) (hk2 : k2 < 25)
    (heq : chordsArr[k1]! = chordsArr[k2]!) : k1 = k2 := by
  have h := chords10_valid
  simp only [chords10ValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h.1.1.2 k1 hk1 k2 hk2 with h1 | h2
  · exact h1
  · exact False.elim (h2 heq)

lemma chordsArr_complete {u v : ℕ} (hu : u < 10) (hv : v < 10) (huv : u < v)
    (hlo : 3 ≤ v - u) (hhi : v - u ≤ 7) : ∃ k < 25, chordsArr[k]! = (u, v) := by
  have h := chords10_valid
  simp only [chords10ValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h2 := h.1.2 u hu v hv
  have hcond : (decide (u < v) = true ∧ decide (3 ≤ v - u) = true) ∧ decide (v - u ≤ 7) = true := by
    simp [huv, hlo, hhi]
  rw [if_pos hcond, List.any_eq_true] at h2
  obtain ⟨k, hk, hkeq⟩ := h2
  exact ⟨k, List.mem_range.mp hk, beq_iff_eq.mp hkeq⟩

lemma dMap10_spec {d : ℕ} (hd : d < 20) {k : ℕ} (hk : k < 25) :
    let r := (dParamsArr[d]!).1
    let flip := (dParamsArr[d]!).2
    let j := (lookupDMap d).toArray[k]!
    j < 25 ∧
    ((dPermVal 10 r flip (chordsArr[k]!).1 = (chordsArr[j]!).1 ∧
      dPermVal 10 r flip (chordsArr[k]!).2 = (chordsArr[j]!).2) ∨
     (dPermVal 10 r flip (chordsArr[k]!).1 = (chordsArr[j]!).2 ∧
      dPermVal 10 r flip (chordsArr[k]!).2 = (chordsArr[j]!).1)) := by
  have h := dMap10_valid
  simp only [dMap10ValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hd_ok := h.2 d hd
  have hk_ok := hd_ok.1.2 k hk
  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hk_ok

lemma dMap10_inj {d : ℕ} (hd : d < 20) {k1 k2 : ℕ} (hk1 : k1 < 25) (hk2 : k2 < 25)
    (heq : (lookupDMap d).toArray[k1]! = (lookupDMap d).toArray[k2]!) : k1 = k2 := by
  have h := dMap10_valid
  simp only [dMap10ValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hd_ok := h.2 d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hd_ok
  rcases hd_ok.2 k1 hk1 k2 hk2 with h1 | h2
  · exact h1
  · exact False.elim (h2 heq)

lemma dMap10_len {d : ℕ} (hd : d < 20) : (lookupDMap d).length = 25 := by
  have h := dMap10_valid
  simp only [dMap10ValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  simpa using (h.2 d hd).1.1

/-- `adjChords` bit specification. -/
lemma adjChords_testBit (m b : Nat) :
    ∀ (k0 : Nat) (cs : List (Nat × Nat)) (acc : Nat),
      (adjChords m k0 cs acc).testBit b =
      (acc.testBit b || (List.range cs.length).any (fun i =>
        m.testBit (k0 + i) &&
          ((1 <<< (10 * (cs[i]!).1 + (cs[i]!).2)) ||| (1 <<< (10 * (cs[i]!).2 + (cs[i]!).1))).testBit b)) := by
  intro k0 cs
  induction cs generalizing k0 with
  | nil => intro acc; simp [adjChords]
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨u, v⟩
    simp only [adjChords, List.length_cons]
    rw [ih (k0 + 1)]
    have hrange : (List.range (tl.length + 1)).any (fun i =>
        m.testBit (k0 + i) &&
          ((1 <<< (10 * (((u, v) :: tl)[i]!).1 + (((u, v) :: tl)[i]!).2)) |||
           (1 <<< (10 * (((u, v) :: tl)[i]!).2 + (((u, v) :: tl)[i]!).1))).testBit b) =
        ((m.testBit k0 && ((1 <<< (10 * u + v)) ||| (1 <<< (10 * v + u))).testBit b) ||
         (List.range tl.length).any (fun i =>
           m.testBit (k0 + 1 + i) &&
             ((1 <<< (10 * (tl[i]!).1 + (tl[i]!).2)) ||| (1 <<< (10 * (tl[i]!).2 + (tl[i]!).1))).testBit b)) := by
      rw [List.range_succ_eq_map, List.any_cons, List.any_map]
      congr 1
      apply congrArg (List.any (List.range tl.length)); funext i
      simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]
      rfl
    rw [hrange]
    cases hm : m.testBit k0
    · simp
    · simp [Nat.testBit_or, Bool.or_assoc]

/-- `applyDLoop` bit specification. -/
lemma applyDLoop_testBit (m b : Nat) :
    ∀ (k0 : Nat) (mp : List Nat) (acc : Nat),
      (applyDLoop m k0 mp acc).testBit b =
      (acc.testBit b || (List.range mp.length).any (fun i =>
        m.testBit (k0 + i) && (1 <<< mp[i]!).testBit b)) := by
  intro k0 mp
  induction mp generalizing k0 with
  | nil => intro acc; simp [applyDLoop]
  | cons hd tl ih =>
    intro acc
    simp only [applyDLoop, List.length_cons]
    rw [ih (k0 + 1)]
    have hrange : (List.range (tl.length + 1)).any (fun i =>
        m.testBit (k0 + i) && (1 <<< (hd :: tl)[i]!).testBit b) =
        ((m.testBit k0 && (1 <<< hd).testBit b) ||
         (List.range tl.length).any (fun i => m.testBit (k0 + 1 + i) && (1 <<< tl[i]!).testBit b)) := by
      rw [List.range_succ_eq_map, List.any_cons, List.any_map]
      congr 1
      apply congrArg (List.any (List.range tl.length)); funext i
      simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]
      rfl
    rw [hrange]
    cases hm : m.testBit k0
    · simp
    · simp [Nat.testBit_or, Bool.or_assoc]

lemma applyD_testBit {d : ℕ} (hd : d < 20) (m b : Nat) :
    (applyD m d).testBit b = true ↔
      ∃ k < 25, m.testBit k = true ∧ (lookupDMap d).toArray[k]! = b := by
  unfold applyD
  rw [applyDLoop_testBit, dMap10_len hd]
  simp only [Nat.zero_testBit, Bool.false_or, Nat.zero_add, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hmk, h1, h2⟩
    have hget : (lookupDMap d)[k]! = (lookupDMap d).toArray[k]! := by simp
    rw [hget] at h1 h2
    exact ⟨k, hk, hmk, by omega⟩
  · rintro ⟨k, hk, hmk, hjeq⟩
    have hget : (lookupDMap d)[k]! = (lookupDMap d).toArray[k]! := by simp
    refine ⟨k, hk, hmk, ?_⟩
    rw [hget, hjeq]; omega

/-- Chord mask of `H : SimpleGraph (Fin 10)`. -/
noncomputable def maskOf10 (H : SimpleGraph (Fin 10)) : Nat :=
  letI := Classical.decRel H.Adj
  (List.range 25).foldl (fun acc k =>
    let (u, v) := chordsArr[k]!
    if hu : u < 10 then
      if hv : v < 10 then
        if H.Adj ⟨u, hu⟩ ⟨v, hv⟩ then acc ||| (1 <<< k) else acc
      else acc
    else acc) 0

lemma maskOf10_testBit (H : SimpleGraph (Fin 10)) (k : ℕ) :
    (maskOf10 H).testBit k = true ↔
      ∃ _hk : k < 25, ∃ (hu : (chordsArr[k]!).1 < 10) (hv : (chordsArr[k]!).2 < 10),
        H.Adj ⟨(chordsArr[k]!).1, hu⟩ ⟨(chordsArr[k]!).2, hv⟩ := by
  classical
  unfold maskOf10
  let p : ℕ → Bool := fun j =>
    let (u, v) := chordsArr[j]!
    if hu : u < 10 then if hv : v < 10 then decide (H.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false else false
  have hfold :
      (List.range 25).foldl (fun acc j =>
        let (u, v) := chordsArr[j]!
        if hu : u < 10 then if hv : v < 10 then if H.Adj ⟨u, hu⟩ ⟨v, hv⟩ then acc ||| (1 <<< j) else acc
        else acc else acc) 0 =
      (List.range 25).foldl (fun acc j => if p j then acc ||| (1 <<< j) else acc) 0 := by
    congr 1; funext acc j; dsimp only [p]; split_ifs <;> simp_all
  rw [hfold, foldl_or_if_testBit_range]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, hpj, hbit⟩
    rw [Nat.testBit_shiftLeft] at hbit
    have hjk : j = k := by
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, Bool.and_eq_true] at hbit
      omega
    subst hjk
    have hb := chordsArr_bounds hj
    dsimp only [p] at hpj
    have hu : (chordsArr[j]!).1 < 10 := by omega
    have hv : (chordsArr[j]!).2 < 10 := by omega
    simp only [hu, hv, ↓reduceDIte, decide_eq_true_eq] at hpj
    exact ⟨hj, hu, hv, hpj⟩
  · rintro ⟨hk, hu, hv, hadj⟩
    refine ⟨k, hk, ?_, testBit_one_shiftLeft_self k⟩
    dsimp only [p]
    simp only [hu, hv, ↓reduceDIte, decide_eq_true_eq]
    exact hadj

lemma maskOf10_testBit_false_of_ge (H : SimpleGraph (Fin 10)) {k : ℕ} (hk : 25 ≤ k) :
    (maskOf10 H).testBit k = false := by
  cases h : (maskOf10 H).testBit k
  · rfl
  · obtain ⟨hlt, _⟩ := (maskOf10_testBit H k).mp h; omega

/-- Full iff characterization: `(adjNat (maskOf10 H)).testBit (10 * a + b) = true ↔ H.Adj a b`! -/
lemma adjNat_testBit_iff {H : SimpleGraph (Fin 10)}
    (hcyc : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H)) (a b : Fin 10) :
    (adjNat (maskOf10 H)).testBit (10 * a.val + b.val) = true ↔ H.Adj a b := by
  have hno : ∀ k : ℕ, 9 ≤ k → k < 10 → ¬ (cycleGraph k ⊑ H) := by
    intro k hk9 hk10; have h9 : k = 9 := by omega
    rw [h9]; exact hno9
  have hbase : baseC10Adj.testBit (10 * a.val + b.val) =
      (List.range 10).any (fun i =>
        ((1 <<< (10 * i + (i + 1) % 10)) ||| (1 <<< (10 * ((i + 1) % 10) + i))).testBit (10 * a.val + b.val)) := by
    unfold baseC10Adj
    have heq : (fun acc i => let j := (i + 1) % 10; acc ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))) =
        (fun acc i => acc ||| ((1 <<< (10 * i + (i + 1) % 10)) ||| (1 <<< (10 * ((i + 1) % 10) + i)))) := by
      funext acc i; simp [Nat.or_assoc]
    rw [heq, foldl_or_testBit_range]; simp
  unfold adjNat
  rw [adjChords_testBit, hbase]
  have hclen : chords.length = 25 := by decide
  rw [hclen]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero,
    decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, hpair⟩ | ⟨k, hk, hmk, hpair⟩)
    · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : 10 * a.val + b.val = 10 * i + (i + 1) % 10 := by omega
        have hai : a.val = i := by omega
        have hbi : b.val = (i + 1) % 10 := by omega
        rw [show a = ⟨i, hi⟩ from Fin.ext hai, show b = ⟨(i + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext hbi]
        exact hcyc ⟨i, hi⟩
      · have heq : 10 * a.val + b.val = 10 * ((i + 1) % 10) + i := by omega
        have hai : a.val = (i + 1) % 10 := by omega
        have hbi : b.val = i := by omega
        rw [show a = ⟨(i + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext hai, show b = ⟨i, hi⟩ from Fin.ext hbi]
        exact (hcyc ⟨i, hi⟩).symm
    · rw [Nat.zero_add] at hmk
      obtain ⟨_, hu, hv, hadj⟩ := (maskOf10_testBit H k).mp hmk
      have hget : chords[k]! = chordsArr[k]! := by simp [chordsArr]
      rw [hget] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : 10 * a.val + b.val = 10 * (chordsArr[k]!).1 + (chordsArr[k]!).2 := by omega
        rw [show a = ⟨(chordsArr[k]!).1, hu⟩ from Fin.ext (by dsimp; omega),
            show b = ⟨(chordsArr[k]!).2, hv⟩ from Fin.ext (by dsimp; omega)]
        exact hadj
      · have heq : 10 * a.val + b.val = 10 * (chordsArr[k]!).2 + (chordsArr[k]!).1 := by omega
        rw [show a = ⟨(chordsArr[k]!).2, hv⟩ from Fin.ext (by dsimp; omega),
            show b = ⟨(chordsArr[k]!).1, hu⟩ from Fin.ext (by dsimp; omega)]
        exact hadj.symm
  · intro hadj
    have hne : a.val ≠ b.val := fun h => H.ne_of_adj hadj (Fin.ext h)
    by_cases hlt : a.val < b.val
    · have hdist := chord_dist_allowed (by omega : 10 ≤ 10) hcyc hno hlt hadj
      rcases hdist with h1 | h9 | ⟨hlo, hhi⟩
      · left; refine ⟨a.val, a.isLt, Or.inl ?_⟩
        have hmod : (a.val + 1) % 10 = b.val := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod]; omega
      · left; refine ⟨b.val, b.isLt, Or.inr ?_⟩
        have hmod : (b.val + 1) % 10 = a.val := by rw [show b.val + 1 = 10 by omega, Nat.mod_self]; omega
        rw [hmod]; omega
      · right
        obtain ⟨k, hk, hkeq⟩ := chordsArr_complete a.isLt b.isLt hlt hlo hhi
        have hget : chords[k]! = chordsArr[k]! := by simp [chordsArr]
        refine ⟨k, hk, ?_, Or.inl ?_⟩
        · rw [Nat.zero_add, maskOf10_testBit]
          refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
          rw [show (⟨(chordsArr[k]!).1, by simp [hkeq]⟩ : Fin 10) = a from Fin.ext (by simp [hkeq]),
              show (⟨(chordsArr[k]!).2, by simp [hkeq]⟩ : Fin 10) = b from Fin.ext (by simp [hkeq])]
          exact hadj
        · simp only [hget, hkeq]; omega
    · have hlt' : b.val < a.val := by omega
      have hdist := chord_dist_allowed (by omega : 10 ≤ 10) hcyc hno hlt' hadj.symm
      rcases hdist with h1 | h9 | ⟨hlo, hhi⟩
      · left; refine ⟨b.val, b.isLt, Or.inr ?_⟩
        have hmod : (b.val + 1) % 10 = a.val := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod]; omega
      · left; refine ⟨a.val, a.isLt, Or.inl ?_⟩
        have hmod : (a.val + 1) % 10 = b.val := by rw [show a.val + 1 = 10 by omega, Nat.mod_self]; omega
        rw [hmod]; omega
      · right
        obtain ⟨k, hk, hkeq⟩ := chordsArr_complete b.isLt a.isLt hlt' hlo hhi
        have hget : chords[k]! = chordsArr[k]! := by simp [chordsArr]
        refine ⟨k, hk, ?_, Or.inr ?_⟩
        · rw [Nat.zero_add, maskOf10_testBit]
          refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
          rw [show (⟨(chordsArr[k]!).1, by simp [hkeq]⟩ : Fin 10) = b from Fin.ext (by simp [hkeq]),
              show (⟨(chordsArr[k]!).2, by simp [hkeq]⟩ : Fin 10) = a from Fin.ext (by simp [hkeq])]
          exact hadj.symm
        · simp only [hget, hkeq]; omega

lemma degOf_eq_degree {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H)) (v : Fin 10) :
    degOf (adjNat (maskOf10 H)) v.val = H.degree v := by
  unfold degOf
  rw [foldl_add_boole_range, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u hu => ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    have hbit := (Finset.mem_filter.mp hu).2
    rw [SimpleGraph.mem_neighborFinset]
    exact (adjNat_testBit_iff hcyc hno9 v ⟨u, _⟩).mp hbit
  · intro u1 _ u2 _ h; exact congrArg Fin.val h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.isLt,
      (adjNat_testBit_iff hcyc hno9 v w).mpr hw⟩, Fin.ext rfl⟩

lemma edgeFinset_card_eq_10 {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H)) :
    H.edgeFinset.card = 10 + popc25 (maskOf10 H) := by
  have hno : ∀ k : ℕ, 9 ≤ k → k < 10 → ¬ (cycleGraph k ⊑ H) := by
    intro k hk9 hk10; have h9 : k = 9 := by omega
    rw [h9]; exact hno9
  rw [edgeFinset_card_eq_upper_pairs H]
  let E := (Finset.univ ×ˢ Finset.univ : Finset (Fin 10 × Fin 10)).filter (fun p => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
  let Ecyc := E.filter (fun p => p.2.val - p.1.val = 1 ∨ p.2.val - p.1.val = 9)
  let Ech  := E.filter (fun p => ¬ (p.2.val - p.1.val = 1 ∨ p.2.val - p.1.val = 9))
  have hpart : E.card = Ecyc.card + Ech.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hEcyc : Ecyc.card = 10 := by
    have hEcyc_univ : (Finset.univ : Finset (Fin 10)).card = Ecyc.card := by
      refine Finset.card_bij (fun (i : Fin 10) _ =>
        if hi : i.val + 1 < 10 then (i, ⟨i.val + 1, hi⟩) else (⟨0, by omega⟩, i)) ?_ ?_ ?_
      · intro i _
        by_cases hi : i.val + 1 < 10
        · simp only [hi, ↓reduceDIte, Ecyc, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩
          have hfin : (⟨i.val + 1, hi⟩ : Fin 10) = ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hi).symm
          rw [hfin]; exact hcyc i
        · simp only [hi, ↓reduceDIte, Ecyc, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨⟨by omega, ?_⟩, Or.inr (by omega)⟩
          have hfin : (⟨0, by omega⟩ : Fin 10) = ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [show i.val + 1 = 10 by omega, Nat.mod_self])
          rw [hfin]; exact (hcyc i).symm
      · intro i1 _ i2 _ heq
        by_cases h1 : i1.val + 1 < 10 <;> by_cases h2 : i2.val + 1 < 10
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq; exact heq.1
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
          have : i1.val = 0 := congrArg Fin.val heq.1
          have : i1.val + 1 = i2.val := congrArg Fin.val heq.2; omega
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
          have : 0 = i2.val := congrArg Fin.val heq.1
          have : i1.val = i2.val + 1 := congrArg Fin.val heq.2; omega
        · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq; exact heq.2
      · intro p hp
        simp only [Ecyc, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        rcases hp.2 with h1 | h9
        · refine ⟨p.1, Finset.mem_univ _, ?_⟩
          have hlt : p.1.val + 1 < 10 := by omega
          simp only [hlt, ↓reduceDIte]
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
        · refine ⟨p.2, Finset.mem_univ _, ?_⟩
          have hnot : ¬ (p.2.val + 1 < 10) := by omega
          simp only [hnot, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    rw [Finset.card_univ, Fintype.card_fin] at hEcyc_univ
    exact hEcyc_univ.symm
  have hEch : Ech.card = popc25 (maskOf10 H) := by
    unfold popc25
    rw [foldl_add_boole_range]
    symm
    refine Finset.card_bij (fun k hk =>
      have hk_lt : k < 25 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hb := chordsArr_bounds hk_lt
      (⟨(chordsArr[k]!).1, by omega⟩, ⟨(chordsArr[k]!).2, by omega⟩)) ?_ ?_ ?_
    · intro k hk
      have hk_lt : k < 25 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hmk := (Finset.mem_filter.mp hk).2
      have hb := chordsArr_bounds hk_lt
      obtain ⟨_, hu, hv, hadj⟩ := (maskOf10_testBit H k).mp hmk
      simp only [Ech, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hb.1, hadj⟩, by omega⟩
    · intro k1 hk1 k2 hk2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hk2).1
      exact chordsArr_inj h1 h2 (Prod.ext (congrArg (fun x => x.1.val) heq) (congrArg (fun x => x.2.val) heq))
    · intro p hp
      simp only [Ech, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      have hdist := chord_dist_allowed (by omega : 10 ≤ 10) hcyc hno hp.1.1 hp.1.2
      rcases hdist with h1 | h9 | ⟨hlo, hhi⟩
      · exact False.elim (hp.2 (Or.inl h1))
      · exact False.elim (hp.2 (Or.inr h9))
      · obtain ⟨k, hk, hkeq⟩ := chordsArr_complete p.1.isLt p.2.isLt hp.1.1 hlo hhi
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, ?_⟩
        · rw [maskOf10_testBit]
          refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
          rw [show (⟨(chordsArr[k]!).1, by simp [hkeq]⟩ : Fin 10) = p.1 from Fin.ext (by simp [hkeq]),
              show (⟨(chordsArr[k]!).2, by simp [hkeq]⟩ : Fin 10) = p.2 from Fin.ext (by simp [hkeq])]
          exact hp.1.2
        · exact Prod.ext (Fin.ext (by simp [hkeq])) (Fin.ext (by simp [hkeq]))
  change E.card = 10 + popc25 (maskOf10 H)
  omega

lemma applyD_maskOf10 (H : SimpleGraph (Fin 10)) {d : ℕ} (hd : d < 20) :
    applyD (maskOf10 H) d =
      maskOf10 (H.comap (dPerm 10 (by omega) (dParamsArr[d]!).1 (dParamsArr[d]!).2).symm) := by
  set r := (dParamsArr[d]!).1
  set flip := (dParamsArr[d]!).2
  set e := dPerm 10 (by omega) r flip
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [applyD_testBit hd, maskOf10_testBit]
  constructor
  · rintro ⟨k, hk, hmk, hjeq⟩
    obtain ⟨hj_lt, hmap⟩ := dMap10_spec hd hk
    rw [hjeq] at hj_lt hmap
    obtain ⟨_, hu, hv, hadj⟩ := (maskOf10_testBit H k).mp hmk
    have hbj := chordsArr_bounds hj_lt
    refine ⟨hj_lt, by omega, by omega, ?_⟩
    change H.Adj (e.symm ⟨(chordsArr[j]!).1, by omega⟩) (e.symm ⟨(chordsArr[j]!).2, by omega⟩)
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he1 : e ⟨(chordsArr[k]!).1, hu⟩ = ⟨(chordsArr[j]!).1, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(chordsArr[k]!).2, hv⟩ = ⟨(chordsArr[j]!).2, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply]; exact hadj
    · have he1 : e ⟨(chordsArr[k]!).1, hu⟩ = ⟨(chordsArr[j]!).2, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(chordsArr[k]!).2, hv⟩ = ⟨(chordsArr[j]!).1, by omega⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply]; exact hadj.symm
  · rintro ⟨hj_lt, hu', hv', hadj'⟩
    have hsurj : ∃ k < 25, (lookupDMap d).toArray[k]! = j := by
      let f : Fin 25 → Fin 25 := fun x => ⟨(lookupDMap d).toArray[x.val]!, (dMap10_spec hd x.isLt).1⟩
      have hinj : Function.Injective f := fun a b hab =>
        Fin.ext (dMap10_inj hd a.isLt b.isLt (congrArg Fin.val hab))
      obtain ⟨⟨k, hk⟩, hfk⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨j, hj_lt⟩
      exact ⟨k, hk, congrArg Fin.val hfk⟩
    obtain ⟨k, hk, hkj⟩ := hsurj
    obtain ⟨_, hmap⟩ := dMap10_spec hd hk
    rw [hkj] at hmap
    have hbk := chordsArr_bounds hk
    refine ⟨k, hk, ?_, hkj⟩
    rw [maskOf10_testBit]
    refine ⟨hk, by omega, by omega, ?_⟩
    change H.Adj (e.symm ⟨(chordsArr[j]!).1, hu'⟩) (e.symm ⟨(chordsArr[j]!).2, hv'⟩) at hadj'
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he1 : e ⟨(chordsArr[k]!).1, by omega⟩ = ⟨(chordsArr[j]!).1, hu'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(chordsArr[k]!).2, by omega⟩ = ⟨(chordsArr[j]!).2, hv'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply] at hadj'; exact hadj'
    · have he1 : e ⟨(chordsArr[k]!).1, by omega⟩ = ⟨(chordsArr[j]!).2, hv'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).1 from dPermFun_val (by omega) _ _ _]; exact h1)
      have he2 : e ⟨(chordsArr[k]!).2, by omega⟩ = ⟨(chordsArr[j]!).1, hu'⟩ :=
        Fin.ext (by rw [show (e _).val = dPermVal 10 r flip (chordsArr[k]!).2 from dPermFun_val (by omega) _ _ _]; exact h2)
      rw [← he1, ← he2, e.symm_apply_apply, e.symm_apply_apply] at hadj'; exact hadj'.symm

/-! ## 5. Dihedral Parity Invariance & Regular-For-Expansion Monotonicity -/

/-- A dihedral permutation preserves cyclic distances (so it preserves parity-equality, antipodal pairs,
    step-3-freeness, and distance-2 relations). -/
def IsDihedralPerm (e : Equiv.Perm (Fin 10)) : Prop :=
  (∀ u v : Fin 10, (e u).val % 2 = (e v).val % 2 ↔ u.val % 2 = v.val % 2) ∧
  (∀ u v : Fin 10, ((e u).val + 10 - (e v).val) % 10 = 3 ∨ ((e v).val + 10 - (e u).val) % 10 = 3 ↔
    (u.val + 10 - v.val) % 10 = 3 ∨ (v.val + 10 - u.val) % 10 = 3) ∧
  (∀ u v : Fin 10, ((e u).val + 2) % 10 = (e v).val ∨ ((e u).val + 8) % 10 = (e v).val ↔
    (u.val + 2) % 10 = v.val ∨ (u.val + 8) % 10 = v.val) ∧
  (∀ u v : Fin 10, ((e u).val + 5) % 10 = (e v).val ↔ (u.val + 5) % 10 = v.val)

lemma isDihedralPerm_refl : IsDihedralPerm (Equiv.refl (Fin 10)) := by
  refine ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

lemma isDihedralPerm_trans {e1 e2 : Equiv.Perm (Fin 10)}
    (h1 : IsDihedralPerm e1) (h2 : IsDihedralPerm e2) : IsDihedralPerm (e1.trans e2) := by
  refine ⟨fun u v => (h2.1 _ _).trans (h1.1 _ _),
          fun u v => (h2.2.1 _ _).trans (h1.2.1 _ _),
          fun u v => (h2.2.2.1 _ _).trans (h1.2.2.1 _ _),
          fun u v => (h2.2.2.2 _ _).trans (h1.2.2.2 _ _)⟩

private lemma dPerm10_par_fin : ∀ (r0 u v : Fin 10) (flip : Bool),
    dPermVal 10 r0.val flip u.val % 2 = dPermVal 10 r0.val flip v.val % 2 ↔ u.val % 2 = v.val % 2 := by decide
private lemma dPerm10_s3_fin : ∀ (r0 u v : Fin 10) (flip : Bool),
    (dPermVal 10 r0.val flip u.val + 10 - dPermVal 10 r0.val flip v.val) % 10 = 3 ∨
    (dPermVal 10 r0.val flip v.val + 10 - dPermVal 10 r0.val flip u.val) % 10 = 3 ↔
    (u.val + 10 - v.val) % 10 = 3 ∨ (v.val + 10 - u.val) % 10 = 3 := by decide
private lemma dPerm10_d2_fin : ∀ (r0 u v : Fin 10) (flip : Bool),
    (dPermVal 10 r0.val flip u.val + 2) % 10 = dPermVal 10 r0.val flip v.val ∨
    (dPermVal 10 r0.val flip u.val + 8) % 10 = dPermVal 10 r0.val flip v.val ↔
    (u.val + 2) % 10 = v.val ∨ (u.val + 8) % 10 = v.val := by decide
private lemma dPerm10_ant_fin : ∀ (r0 u v : Fin 10) (flip : Bool),
    (dPermVal 10 r0.val flip u.val + 5) % 10 = dPermVal 10 r0.val flip v.val ↔
    (u.val + 5) % 10 = v.val := by decide
private lemma dPerm10_cyc_fin : ∀ (r0 i : Fin 10) (flip : Bool),
    dPermVal 10 r0.val flip ((i.val + 1) % 10) = (dPermVal 10 r0.val flip i.val + 1) % 10 ∨
    dPermVal 10 r0.val flip i.val = (dPermVal 10 r0.val flip ((i.val + 1) % 10) + 1) % 10 := by decide

lemma isDihedralPerm_dPerm (r : ℕ) (flip : Bool) : IsDihedralPerm (dPerm 10 (by omega) r flip) := by
  have hr : ∀ u : Fin 10, (dPerm 10 (by omega) r flip u).val = dPermVal 10 (r % 10) flip u.val := by
    intro u
    rw [show (dPerm 10 (by omega) r flip u).val = dPermVal 10 r flip u.val from dPermFun_val (by omega) _ _ _]
    cases flip <;> simp only [dPermVal, Bool.false_eq_true, ↓reduceIte]
    · rw [Nat.add_mod r, Nat.mod_eq_of_lt u.isLt]
    · have hlt := Nat.mod_lt r (by omega : 0 < 10)
      have hdiv := Nat.div_add_mod r 10
      have hsub : r + 10 - u.val = (r % 10 + 10 - u.val) + 10 * (r / 10) := by omega
      rw [hsub, Nat.add_mul_mod_self_left]
  let r0 : Fin 10 := ⟨r % 10, Nat.mod_lt r (by omega)⟩
  refine ⟨fun u v => by rw [hr u, hr v]; exact dPerm10_par_fin r0 u v flip,
          fun u v => by rw [hr u, hr v]; exact dPerm10_s3_fin r0 u v flip,
          fun u v => by rw [hr u, hr v]; exact dPerm10_d2_fin r0 u v flip,
          fun u v => by rw [hr u, hr v]; exact dPerm10_ant_fin r0 u v flip⟩

lemma isRegular_of_iso {G H : SimpleGraph (Fin 10)} {e : Equiv.Perm (Fin 10)}
    (he : IsDihedralPerm e) (hiso : G ≃g H) (hfun : ∀ x, hiso x = e x)
    (hreg : IsRegularForExpansion G) : IsRegularForExpansion H := by
  have hpar_inv : ∀ u v : Fin 10, (e.symm u).val % 2 = (e.symm v).val % 2 ↔ u.val % 2 = v.val % 2 := by
    intro u v; simpa using (he.1 (e.symm u) (e.symm v)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro u v hadj
    have h1 : G.Adj (hiso.symm u) (hiso.symm v) := hiso.symm.map_rel_iff.mpr hadj
    have hsym : ∀ w, hiso.symm w = e.symm w := fun w => by
      apply hiso.injective; rw [hiso.apply_symm_apply, hfun, e.apply_symm_apply]
    rw [hsym u, hsym v] at h1
    intro hpar; exact hreg.1 _ _ h1 ((hpar_inv u v).mpr hpar)
  · intro u v hne hpar
    have hsym : ∀ w, hiso.symm w = e.symm w := fun w => by
      apply hiso.injective; rw [hiso.apply_symm_apply, hfun, e.apply_symm_apply]
    obtain ⟨p4, p6⟩ := hreg.2.1 (e.symm u) (e.symm v) (fun h => hne (e.symm.injective h)) ((hpar_inv u v).mpr hpar)
    refine ⟨?_, ?_⟩
    · simpa [hfun] using hasSimplePathOfLen_of_iso hiso p4
    · simpa [hfun] using hasSimplePathOfLen_of_iso hiso p6
  · intro u v hpar
    obtain ⟨p5, p7⟩ := hreg.2.2 (e.symm u) (e.symm v) (fun h => hpar ((hpar_inv u v).mp h))
    refine ⟨?_, ?_⟩
    · simpa [hfun] using hasSimplePathOfLen_of_iso hiso p5
    · simpa [hfun] using hasSimplePathOfLen_of_iso hiso p7

lemma hasSimplePathOfLen_symm {V : Type*} {H : SimpleGraph V} {edges : ℕ} {u v : V}
    (hp : HasSimplePathOfLen H edges u v) : HasSimplePathOfLen H edges v u := by
  obtain ⟨L, ⟨hnd, hch⟩, hlen, h0, hl⟩ := hp
  refine ⟨L.reverse, ⟨List.nodup_reverse.mpr hnd, ?_⟩, by simp [hlen], ?_, ?_⟩
  · rw [isChain_iff_getElem]
    intro i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have hstep := (isChain_iff_getElem L).mp hch (L.length - 1 - (i + 1)) (by omega)
    have hidx : L[L.length - 1 - (i + 1) + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by congr 1; omega
    rw [hidx] at hstep
    exact hstep.symm
  · simp only [List.getElem_reverse]; convert hl using 2; omega
  · simp only [List.getElem_reverse]; convert h0 using 2; omega

/-- If `H` is a bipartite `C_{10}` supergraph whose chord mask contains a dihedral copy of
    `lookupMinReg mr` (`mr < 20`), then `H` is `IsRegularForExpansion`! -/
lemma isRegular_of_submask_minReg {H : SimpleGraph (Fin 10)}
    (hcyc : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    (hbip : (maskOf10 H &&& evenMask) = 0)
    {mr d : ℕ} (hmr : mr < 20) (hd : d < 20)
    (hsub : (maskOf10 H &&& applyD (lookupMinReg mr) d) = applyD (lookupMinReg mr) d) :
    IsRegularForExpansion H := by
  -- First show `H` is bipartite on `(EvenPart, OddPart)`
  have hH_bip : ∀ u v : Fin 10, H.Adj u v → u.val % 2 ≠ v.val % 2 := by
    intro u v hadj
    have hno : ∀ k : ℕ, 9 ≤ k → k < 10 → ¬ (cycleGraph k ⊑ H) := by
      intro k hk9 hk10; have h9 : k = 9 := by omega
      rwa [h9]
    have hne : u.val ≠ v.val := fun h => H.ne_of_adj hadj (Fin.ext h)
    have hstep : ∀ a b : Fin 10, a.val < b.val → H.Adj a b → a.val % 2 ≠ b.val % 2 := by
      intro a b hab hadj'
      rcases chord_dist_allowed (by omega : 10 ≤ 10) hcyc hno hab hadj' with h1 | h9 | ⟨hlo, hhi⟩
      · omega
      · omega
      · obtain ⟨k, hk, hkeq⟩ := chordsArr_complete a.isLt b.isLt hab hlo hhi
        have hmk : (maskOf10 H).testBit k = true := by
          rw [maskOf10_testBit]
          refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
          rw [show (⟨(chordsArr[k]!).1, by simp [hkeq]⟩ : Fin 10) = a from Fin.ext (by simp [hkeq]),
              show (⟨(chordsArr[k]!).2, by simp [hkeq]⟩ : Fin 10) = b from Fin.ext (by simp [hkeq])]
          exact hadj'
        have hev_false : evenMask.testBit k = false := by
          have h0 := congrArg (fun x => x.testBit k) hbip
          rw [Nat.testBit_and, hmk, Bool.true_and, Nat.zero_testBit] at h0
          exact h0
        have hpar_iff := (chordsArr_bounds hk).2.2.2.2
        rw [hkeq] at hpar_iff
        intro heq; apply Bool.false_ne_true
        rw [← hev_false]; exact hpar_iff.mpr (by omega)
    by_cases hlt : u.val < v.val
    · exact hstep u v hlt hadj
    · exact Ne.symm (hstep v u (by omega) hadj.symm)
  -- Pull back `H` by `e := dPerm 10 _ r flip` (so `H0 := H.comap e` contains `lookupMinReg mr`!)
  set r := (dParamsArr[d]!).1
  set flip := (dParamsArr[d]!).2
  set e := dPerm 10 (by omega) r flip
  let H0 := H.comap e
  let hH0_iso : H0 ≃g H := { toEquiv := e, map_rel_iff' := Iff.rfl }
  -- Show every bit of `adjNat (minRegMasks[mr]!)` is an edge of `H0`!
  have hmr_eq : lookupMinReg mr = minRegMasks[mr]! := by
    have hs := s3Lists_valid
    simp only [s3ListsValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
    exact hs.1.1.1.1.1.1.1.2 mr hmr
  have hcyc0 : ∀ i : Fin 10, H0.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
    -- `H0 = H.comap e = H.comap (e.symm).symm`, and `e` maps base cycle edges to base cycle edges
    intro i
    change H.Adj (e i) (e ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    have he_inv := dPerm_preserves_cycle (by omega : 2 ≤ 10) r flip (H := H) hcyc
    -- Actually prove directly by finite check on `r % 10, flip, i`!
    have hstep : ∀ (a b : Fin 10), (b.val = (a.val + 1) % 10 ∨ a.val = (b.val + 1) % 10) → H.Adj a b := by
      rintro a b (h1 | h2)
      · rw [show b = ⟨(a.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext h1]; exact hcyc a
      · rw [show a = ⟨(b.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext h2]; exact (hcyc b).symm
    apply hstep
    have hval : ∀ u : Fin 10, (e u).val = dPermVal 10 (r % 10) flip u.val := by
      intro u
      rw [show (e u).val = dPermVal 10 r flip u.val from dPermFun_val (by omega) _ _ _]
      cases flip <;> simp only [dPermVal, Bool.false_eq_true, ↓reduceIte]
      · rw [Nat.add_mod r, Nat.mod_eq_of_lt u.isLt]
      · have hlt := Nat.mod_lt r (by omega : 0 < 10)
        have hdiv := Nat.div_add_mod r 10
        have hsub : r + 10 - u.val = (r % 10 + 10 - u.val) + 10 * (r / 10) := by omega
        rw [hsub, Nat.add_mul_mod_self_left]
    rw [hval, hval]
    exact dPerm10_cyc_fin ⟨r % 10, Nat.mod_lt r (by omega)⟩ i flip
  have hsub_H0 : ∀ k < 25, (minRegMasks[mr]!).testBit k = true → (maskOf10 H0).testBit k = true := by
    intro k hk hbit
    have hbit_img : (applyD (lookupMinReg mr) d).testBit ((lookupDMap d).toArray[k]!) = true := by
      rw [applyD_testBit hd]; exact ⟨k, hk, hmr_eq ▸ hbit, rfl⟩
    have hbit_H : (maskOf10 H).testBit ((lookupDMap d).toArray[k]!) = true := by
      have h0 := congrArg (fun x => x.testBit ((lookupDMap d).toArray[k]!)) hsub
      rw [Nat.testBit_and, hbit_img, Bool.and_true] at h0
      exact h0
    have happly := applyD_maskOf10 H0 hd
    have hcomap_eq : H0.comap e.symm = H := by
      ext u v; change H.Adj (e (e.symm u)) (e (e.symm v)) ↔ H.Adj u v; simp
    rw [hcomap_eq] at happly
    have hbit_apply : (applyD (maskOf10 H0) d).testBit ((lookupDMap d).toArray[k]!) = true := by
      rw [happly]; exact hbit_H
    obtain ⟨k', hk', hmk', hkeq⟩ := (applyD_testBit hd _ _).mp hbit_apply
    have heq_kk : k' = k := dMap10_inj hd hk' hk hkeq
    exact heq_kk ▸ hmk'
  have hno9_0 : ¬ (cycleGraph 9 ⊑ H0) := fun h => hno9 ((isContained_of_iso hH0_iso).mp h)
  have hadj_mr : ∀ a b : Fin 10, (adjNat minRegMasks[mr]!).testBit (10 * a.val + b.val) = true → H0.Adj a b := by
    intro a b hbit
    rw [← adjNat_testBit_iff hcyc0 hno9_0]
    unfold adjNat at hbit ⊢
    rw [adjChords_testBit] at hbit ⊢
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hbit ⊢
    rcases hbit with hb | ⟨k, hk, hmk, hp⟩
    · exact Or.inl hb
    · have hclen : chords.length = 25 := by decide
      rw [Nat.zero_add] at hmk
      exact Or.inr ⟨k, hk, by simpa only [Nat.zero_add] using hsub_H0 k (hclen ▸ hk) hmk, hp⟩
  -- Unpack `minRegs_verified` at `mr` -> `IsRegularForExpansion H0`!
  have hreg0 : IsRegularForExpansion H0 := by
    have hv := minRegs_verified
    rw [List.all_eq_true] at hv
    have hmr_ok := hv mr (List.mem_range.mpr hmr)
    unfold checkMinRegOne at hmr_ok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hmr_ok
    have hpairs := hmr_ok.2
    have hH0_bip : ∀ u v : Fin 10, H0.Adj u v → u.val % 2 ≠ v.val % 2 := by
      intro u v hadj hpar
      exact hH_bip (e u) (e v) hadj ((isDihedralPerm_dPerm r flip).1 u v |>.mpr hpar)
    have hordered : ∀ u v : Fin 10, u.val < v.val →
        (u.val % 2 = v.val % 2 → HasSimplePathOfLen H0 4 u v ∧ HasSimplePathOfLen H0 6 u v) ∧
        (u.val % 2 ≠ v.val % 2 → HasSimplePathOfLen H0 5 u v ∧ HasSimplePathOfLen H0 7 u v) := by
      intro u v huv
      have hp := hpairs u.val u.isLt v.val v.isLt
      have hnotle : ¬ (v.val ≤ u.val) := by omega
      rw [if_neg hnotle] at hp
      by_cases hpar : u.val % 2 = v.val % 2
      · constructor
        · intro _
          simp only [hpar, beq_self_eq_true, ↓reduceIte] at hp
          simp only [Bool.and_eq_true] at hp
          have hp4 := hp.1.1.1.1.2
          have hp6 := hp.2
          rw [c10_path_eq] at hp4 hp6
          obtain ⟨_, L4, hP4, hlen4, h04, hl4⟩ := checkPathN_sound hadj_mr hp4
          obtain ⟨_, L6, hP6, hlen6, h06, hl6⟩ := checkPathN_sound hadj_mr hp6
          exact ⟨⟨L4, hP4, hlen4, Fin.ext (congrArg Fin.val h04), Fin.ext hl4⟩,
                 ⟨L6, hP6, hlen6, Fin.ext (congrArg Fin.val h06), Fin.ext hl6⟩⟩
        · intro hne; exact False.elim (hne hpar)
      · constructor
        · intro heq; exact False.elim (hpar heq)
        · intro _
          have hbf : (u.val % 2 == v.val % 2) = false := by simp [hpar]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp
          simp only [Bool.and_eq_true] at hp
          have hp5 := hp.1.1.1.1.2
          have hp7 := hp.2
          rw [c10_path_eq] at hp5 hp7
          obtain ⟨_, L5, hP5, hlen5, h05, hl5⟩ := checkPathN_sound hadj_mr hp5
          obtain ⟨_, L7, hP7, hlen7, h07, hl7⟩ := checkPathN_sound hadj_mr hp7
          exact ⟨⟨L5, hP5, hlen5, Fin.ext (congrArg Fin.val h05), Fin.ext hl5⟩,
                 ⟨L7, hP7, hlen7, Fin.ext (congrArg Fin.val h07), Fin.ext hl7⟩⟩
    refine ⟨hH0_bip, ?_, ?_⟩
    · intro u v hne hpar
      have hnv : u.val ≠ v.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · exact (hordered u v hlt).1 hpar
      · obtain ⟨p4, p6⟩ := (hordered v u hgt).1 hpar.symm
        exact ⟨hasSimplePathOfLen_symm p4, hasSimplePathOfLen_symm p6⟩
    · intro u v hpar
      have hnv : u.val ≠ v.val := fun h => hpar (by rw [h])
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · exact (hordered u v hlt).2 hpar
      · obtain ⟨p5, p7⟩ := (hordered v u hgt).2 hpar.symm
        exact ⟨hasSimplePathOfLen_symm p5, hasSimplePathOfLen_symm p7⟩
  exact isRegular_of_iso (e := e) (isDihedralPerm_dPerm r flip) hH0_iso (fun _ => rfl) hreg0

/-! ## 6. Two-Case `558`-Node Classification Theorem -/

lemma checkTransList_get {idx m adj : Nat} :
    ∀ (k0 : Nat) (cs : List (Nat × Nat)) (rs : List (Nat × Nat × Nat)),
      checkTransList idx m adj k0 cs rs = true →
      ∀ i < cs.length,
        let c := k0 + i
        let (u, v) := cs[i]!
        let (kind, a, b) := rs[i]!
        m.testBit c = true ∨ (idx < 58 ∧ evenMask.testBit c = true) ∨
        (kind = 1 ∧ checkPath adj a 8 u v = true) ∨
        (kind = 2 ∧ (if idx < 58 then a < 58 else 58 ≤ a ∧ a < 538) ∧ b < 20 ∧ applyD (m ||| (1 <<< c)) b = lookupExc a) ∨
        (kind = 3 ∧ idx < 58 ∧ a < 20 ∧ b < 20 ∧ ((m ||| (1 <<< c)) &&& applyD (lookupMinReg a) b) = applyD (lookupMinReg a) b) := by
  intro k0 cs
  induction cs generalizing k0 with
  | nil => intro _ _ i hi; simp at hi
  | cons ch ctl ih =>
    intro rs hchk i hi
    cases rs with
    | nil => simp [checkTransList] at hchk
    | cons r rtl =>
      rcases ch with ⟨u, v⟩
      rcases r with ⟨kind, a, b⟩
      simp only [checkTransList, Bool.and_eq_true] at hchk
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero]
        have hok := hchk.1
        by_cases hm : m.testBit k0 = true
        · exact Or.inl hm
        · rw [if_neg hm] at hok
          by_cases hskip : idx < 58 ∧ evenMask.testBit k0 = true
          · exact Or.inr (Or.inl hskip)
          · have hsf : ¬ (decide (idx < 58) = true ∧ evenMask.testBit k0 = true) := by
              simpa [decide_eq_true_eq] using hskip
            rw [if_neg hsf] at hok
            by_cases hk1 : kind = 1
            · rw [if_pos (beq_iff_eq.mpr hk1)] at hok
              exact Or.inr (Or.inr (Or.inl ⟨hk1, hok⟩))
            · rw [if_neg (by simp [hk1])] at hok
              by_cases hk2 : kind = 2
              · rw [if_pos (beq_iff_eq.mpr hk2)] at hok
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
                refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk2, ?_, hok.1.2, hok.2⟩)))
                split_ifs with hlt <;> simp_all
              · rw [if_neg (by simp [hk2])] at hok
                by_cases hk3 : kind = 3
                · rw [if_pos (beq_iff_eq.mpr hk3)] at hok
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk3, hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩)))
                · rw [if_neg (by simp [hk3])] at hok; cases hok
      | succ j =>
        simp only [List.length_cons] at hi
        have hrec := ih (k0 + 1) rtl hchk.2 j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrec

/-- Shared one-chord extension step from `H'` (mapped to `lookupExc idx`) to `H` (with one extra chord `c`). -/
private lemma step_one_chord {H H' : SimpleGraph (Fin 10)} {idx : ℕ}
    (hidx : idx < 538) (hH'le : H' ≤ H)
    (hcycH : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H))
    {e : Equiv.Perm (Fin 10)} (he : IsDihedralPerm e)
    (hmask1' : maskOf10 (H'.comap e.symm) = lookupExc idx)
    (hcyc1' : ∀ i : Fin 10, (H'.comap e.symm).Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    {c : ℕ} (hc : c < 25)
    (hH'_def : ∀ a b : Fin 10, H'.Adj a b ↔ H.Adj a b ∧
      ¬ ((a.val = (chordsArr[c]!).1 ∧ b.val = (chordsArr[c]!).2) ∨
         (a.val = (chordsArr[c]!).2 ∧ b.val = (chordsArr[c]!).1)))
    (hc_in_H : (maskOf10 H).testBit c = true)
    (hbip_if : idx < 58 → (maskOf10 H &&& evenMask) = 0) :
    IsRegularForExpansion H ∨
    ∃ a < 538, (if idx < 58 then a < 58 else 58 ≤ a) ∧
      ∃ e' : Equiv.Perm (Fin 10), IsDihedralPerm e' ∧
        maskOf10 (H.comap e'.symm) = lookupExc a ∧
        (∀ i : Fin 10, (H.comap e'.symm).Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
  let H1 := H.comap e.symm
  have hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ := fun i => hH'le (hcyc1' i)
  have hno9_1 : ¬ (cycleGraph 9 ⊑ H1) := fun h => hno9 ((isContained_of_iso (pushGraphIso H e)).mp h)
  have hno9_1' : ¬ (cycleGraph 9 ⊑ H'.comap e.symm) := fun ⟨cop⟩ =>
    hno9_1 ⟨⟨(SimpleGraph.Hom.ofLE (G₁ := H'.comap e.symm) (G₂ := H1) (fun _ _ h => hH'le h)).comp cop.toHom, cop.injective⟩⟩
  have hno1 : ∀ k : ℕ, 9 ≤ k → k < 10 → ¬ (cycleGraph k ⊑ H1) := by
    intro k hk9 hk10; have h9 : k = 9 := by omega
    rwa [h9]
  obtain ⟨_, hu, hv, hadj_uv⟩ := (maskOf10_testBit H c).mp hc_in_H
  set eu := e ⟨(chordsArr[c]!).1, hu⟩
  set ev := e ⟨(chordsArr[c]!).2, hv⟩
  have hadj1_e : H1.Adj eu ev := by
    change H.Adj (e.symm (e _)) (e.symm (e _)); simp only [Equiv.symm_apply_apply]; exact hadj_uv
  have hnot1'_e : ¬ (H'.comap e.symm).Adj eu ev := by
    intro h
    change H'.Adj (e.symm (e _)) (e.symm (e _)) at h
    simp only [Equiv.symm_apply_apply] at h
    exact ((hH'_def _ _).mp h).2 (Or.inl ⟨rfl, rfl⟩)
  have hpair_chord : ∃ c1 < 25, chordsArr[c1]! = (eu.val, ev.val) ∨ chordsArr[c1]! = (ev.val, eu.val) := by
    have hne : eu.val ≠ ev.val := fun h => H1.ne_of_adj hadj1_e (Fin.ext h)
    by_cases hlt : eu.val < ev.val
    · rcases chord_dist_allowed (by omega : 10 ≤ 10) hcyc1 hno1 hlt hadj1_e with h1 | h9 | ⟨hlo, hhi⟩
      · exfalso; apply hnot1'_e
        rw [show ev = ⟨(eu.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        exact hcyc1' eu
      · exfalso; apply hnot1'_e
        rw [show eu = ⟨(ev.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; rw [show ev.val + 1 = 10 by omega, Nat.mod_self]; omega)]
        exact (hcyc1' ev).symm
      · obtain ⟨c1, hc1, hceq⟩ := chordsArr_complete eu.isLt ev.isLt hlt hlo hhi
        exact ⟨c1, hc1, Or.inl hceq⟩
    · have hlt' : ev.val < eu.val := by omega
      rcases chord_dist_allowed (by omega : 10 ≤ 10) hcyc1 hno1 hlt' hadj1_e.symm with h1 | h9 | ⟨hlo, hhi⟩
      · exfalso; apply hnot1'_e
        rw [show eu = ⟨(ev.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        exact (hcyc1' ev).symm
      · exfalso; apply hnot1'_e
        rw [show ev = ⟨(eu.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; rw [show eu.val + 1 = 10 by omega, Nat.mod_self]; omega)]
        exact hcyc1' eu
      · obtain ⟨c1, hc1, hceq⟩ := chordsArr_complete ev.isLt eu.isLt hlt' hlo hhi
        exact ⟨c1, hc1, Or.inr hceq⟩
  obtain ⟨c1, hc1, hc1_eq⟩ := hpair_chord
  have hc1_not_in : (lookupExc idx).testBit c1 = false := by
    rw [← hmask1']
    cases hbit : (maskOf10 (H'.comap e.symm)).testBit c1
    · rfl
    · exfalso
      obtain ⟨_, hu1, hv1, hadj1'⟩ := (maskOf10_testBit (H'.comap e.symm) c1).mp hbit
      rcases hc1_eq with heq | heq
      · apply hnot1'_e
        rw [show eu = ⟨(chordsArr[c1]!).1, hu1⟩ from Fin.ext (by simp [heq]),
            show ev = ⟨(chordsArr[c1]!).2, hv1⟩ from Fin.ext (by simp [heq])]; exact hadj1'
      · apply hnot1'_e
        rw [show ev = ⟨(chordsArr[c1]!).1, hu1⟩ from Fin.ext (by simp [heq]),
            show eu = ⟨(chordsArr[c1]!).2, hv1⟩ from Fin.ext (by simp [heq])]; exact hadj1'.symm
  have hmask1_eq : maskOf10 H1 = lookupExc idx ||| (1 <<< c1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_or, Bool.or_eq_true, ← hmask1']
    by_cases hkc1 : k = c1
    · subst k
      simp only [testBit_one_shiftLeft_self, or_true, iff_true]
      rw [maskOf10_testBit]
      have hbc1 := chordsArr_bounds hc1
      refine ⟨hc1, by omega, by omega, ?_⟩
      rcases hc1_eq with heq | heq
      · rw [show (⟨(chordsArr[c1]!).1, by omega⟩ : Fin 10) = eu from Fin.ext (by simp [heq]),
            show (⟨(chordsArr[c1]!).2, by omega⟩ : Fin 10) = ev from Fin.ext (by simp [heq])]
        exact hadj1_e
      · rw [show (⟨(chordsArr[c1]!).1, by omega⟩ : Fin 10) = ev from Fin.ext (by simp [heq]),
            show (⟨(chordsArr[c1]!).2, by omega⟩ : Fin 10) = eu from Fin.ext (by simp [heq])]
        exact hadj1_e.symm
    · have hbit_false : (1 <<< c1).testBit k = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : c1 ≤ k
        · simp only [hle, decide_true, Bool.true_and]
          cases hsub : (1 : Nat).testBit (k - c1)
          · rfl
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hsub; omega
        · simp [hle]
      rw [hbit_false, Bool.false_eq_true, or_false, maskOf10_testBit, maskOf10_testBit]
      constructor
      · rintro ⟨hk, hu_k, hv_k, hadj_k⟩
        refine ⟨hk, hu_k, hv_k, (hH'_def _ _).mpr ⟨hadj_k, ?_⟩⟩
        have hbk := chordsArr_bounds hk
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have he1 : (⟨(chordsArr[k]!).1, hu_k⟩ : Fin 10) = eu := by
            rw [← e.apply_symm_apply ⟨(chordsArr[k]!).1, hu_k⟩]; exact congrArg e (Fin.ext h1)
          have he2 : (⟨(chordsArr[k]!).2, hv_k⟩ : Fin 10) = ev := by
            rw [← e.apply_symm_apply ⟨(chordsArr[k]!).2, hv_k⟩]; exact congrArg e (Fin.ext h2)
          rcases hc1_eq with hceq | hceq
          · exact hkc1 (chordsArr_inj hk hc1 (Prod.ext (by rw [hceq]; exact congrArg Fin.val he1) (by rw [hceq]; exact congrArg Fin.val he2)))
          · have : eu.val < ev.val := by rw [← congrArg Fin.val he1, ← congrArg Fin.val he2]; exact hbk.1
            have : ev.val < eu.val := by have := chordsArr_bounds hc1; rw [hceq] at this; exact this.1
            omega
        · have he1 : (⟨(chordsArr[k]!).1, hu_k⟩ : Fin 10) = ev := by
            rw [← e.apply_symm_apply ⟨(chordsArr[k]!).1, hu_k⟩]; exact congrArg e (Fin.ext h1)
          have he2 : (⟨(chordsArr[k]!).2, hv_k⟩ : Fin 10) = eu := by
            rw [← e.apply_symm_apply ⟨(chordsArr[k]!).2, hv_k⟩]; exact congrArg e (Fin.ext h2)
          rcases hc1_eq with hceq | hceq
          · have : ev.val < eu.val := by rw [← congrArg Fin.val he1, ← congrArg Fin.val he2]; exact hbk.1
            have : eu.val < ev.val := by have := chordsArr_bounds hc1; rw [hceq] at this; exact this.1
            omega
          · exact hkc1 (chordsArr_inj hk hc1 (Prod.ext (by rw [hceq]; exact congrArg Fin.val he1) (by rw [hceq]; exact congrArg Fin.val he2)))
      · rintro ⟨hk, hu_k, hv_k, hadj_k⟩
        exact ⟨hk, hu_k, hv_k, ((hH'_def _ _).mp hadj_k).1⟩
  -- Unpack `exc_verified_of_lt idx hidx`
  obtain ⟨row, st4, st3, incomp, I0, I1, st2, hexc⟩ := exc_verified_of_lt idx hidx
  unfold checkExcOne at hexc
  simp only [Bool.and_eq_true] at hexc
  have htrans := hexc.1.1.1.1.1.1.1.2
  have hclen : chords.length = 25 := by decide
  have hstep := checkTransList_get 0 chords row htrans c1 (hclen ▸ hc1)
  have hget : chords[c1]! = chordsArr[c1]! := by simp [chordsArr]
  simp only [Nat.zero_add, hget] at hstep
  set a := (row[c1]!).2.1
  set b := (row[c1]!).2.2
  rcases hstep with hm_set | ⟨hlt58, hev_c1⟩ | ⟨_, hpath8⟩ | ⟨_, ha_rng, hb_lt, happly⟩ | ⟨_, hlt58, ha_lt, hb_lt, hsub_mr⟩
  · exact False.elim (Bool.false_ne_true (hc1_not_in.symm.trans hm_set))
  · exfalso
    have hbipH := hbip_if hlt58
    have hc_not_ev : evenMask.testBit c = false := by
      have h0 := congrArg (fun x => x.testBit c) hbipH
      rw [Nat.testBit_and, hc_in_H, Bool.true_and, Nat.zero_testBit] at h0; exact h0
    have hpar_c : (chordsArr[c]!).1 % 2 ≠ (chordsArr[c]!).2 % 2 := by
      have hiff := (chordsArr_bounds hc).2.2.2.2
      have hltc := (chordsArr_bounds hc).1
      intro hpe; apply Bool.false_ne_true; rw [← hc_not_ev]; exact hiff.mpr (by omega)
    have hpar_e : eu.val % 2 ≠ ev.val % 2 := fun h => hpar_c ((he.1 _ _).mp h)
    have hpar_c1 := ((chordsArr_bounds hc1).2.2.2.2).mp hev_c1
    have hlt_c1 := (chordsArr_bounds hc1).1
    rcases hc1_eq with heq | heq <;> rw [heq] at hpar_c1 hlt_c1 <;> dsimp only at hpar_c1 hlt_c1 <;> omega
  · exfalso
    rw [c10_path_eq] at hpath8
    have hadj_snd : ∀ x y : Fin 10, (adjNat (lookupExc idx)).testBit (10 * x.val + y.val) = true → H1.Adj x y := by
      intro x y hbit
      rw [← hmask1'] at hbit
      exact hH'le ((adjNat_testBit_iff hcyc1' hno9_1' x y).mp hbit)
    obtain ⟨hu1, L, hP, hlen, hhd, hlast⟩ := checkPathN_sound hadj_snd hpath8
    have hbc1 := chordsArr_bounds hc1
    have hclose : H1.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      have hl_eq : L[L.length - 1]'(by omega) = ⟨(chordsArr[c1]!).2, by omega⟩ :=
        Fin.ext (by simpa [hlen] using hlast)
      rw [hl_eq, hhd]
      have hbit_c1 : (maskOf10 H1).testBit c1 = true := by rw [hmask1_eq]; exact testBit_or_one_shiftLeft_self _ _
      obtain ⟨_, _, _, hadj_c1⟩ := (maskOf10_testBit H1 c1).mp hbit_c1
      exact hadj_c1.symm
    exact hno9_1 (cycleGraph_of_simplePath_and_edge hP hlen (by omega) hclose)
  · right
    set r2 := (dParamsArr[b]!).1
    set fl2 := (dParamsArr[b]!).2
    set e2 := dPerm 10 (by omega) r2 fl2
    have ha538 : a < 538 := by split_ifs at ha_rng <;> omega
    have ha_side : if idx < 58 then a < 58 else 58 ≤ a := by split_ifs at ha_rng ⊢ <;> omega
    refine ⟨a, ha538, ha_side, e.trans e2, isDihedralPerm_trans he (isDihedralPerm_dPerm r2 fl2), ?_, ?_⟩
    · have hcomap : H.comap (e.trans e2).symm = H1.comap e2.symm := rfl
      rw [hcomap, ← applyD_maskOf10 H1 hb_lt, hmask1_eq, happly]
    · have hcomap : H.comap (e.trans e2).symm = H1.comap e2.symm := rfl
      rw [hcomap]
      exact dPerm_preserves_cycle (by omega) r2 fl2 hcyc1
  · left
    -- `H1` is bipartite and contains a dihedral copy of `lookupMinReg a` (`a < 20`)!
    have hbipH := hbip_if hlt58
    have hpar_H : ∀ x y : Fin 10, H.Adj x y → x.val % 2 ≠ y.val % 2 := by
      have hnoH : ∀ m : ℕ, 9 ≤ m → m < 10 → ¬ (cycleGraph m ⊑ H) := by
        intro m hm9 hm10; have h9 : m = 9 := by omega
        rwa [h9]
      have hstep : ∀ x y : Fin 10, x.val < y.val → H.Adj x y → x.val % 2 ≠ y.val % 2 := by
        intro x y hxy hadj
        rcases chord_dist_allowed (by omega : 10 ≤ 10) hcycH hnoH hxy hadj with h1 | h9 | ⟨hlo, hhi⟩
        · omega
        · omega
        · obtain ⟨k, hk, hkeq⟩ := chordsArr_complete x.isLt y.isLt hxy hlo hhi
          have hmk : (maskOf10 H).testBit k = true := by
            rw [maskOf10_testBit]
            refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
            rw [show (⟨(chordsArr[k]!).1, by simp [hkeq]⟩ : Fin 10) = x from Fin.ext (by simp [hkeq]),
                show (⟨(chordsArr[k]!).2, by simp [hkeq]⟩ : Fin 10) = y from Fin.ext (by simp [hkeq])]
            exact hadj
          have hev0 : evenMask.testBit k = false := by
            have h0 := congrArg (fun z => z.testBit k) hbipH
            rw [Nat.testBit_and, hmk, Bool.true_and, Nat.zero_testBit] at h0; exact h0
          have hpar_iff := (chordsArr_bounds hk).2.2.2.2
          rw [hkeq] at hpar_iff
          intro heq; apply Bool.false_ne_true; rw [← hev0]; exact hpar_iff.mpr (by omega)
      intro x y hxy
      have hne : x.val ≠ y.val := fun h => H.ne_of_adj hxy (Fin.ext h)
      by_cases hlt : x.val < y.val
      · exact hstep x y hlt hxy
      · exact Ne.symm (hstep y x (by omega) hxy.symm)
    have hbipH1 : (maskOf10 H1 &&& evenMask) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hm : (maskOf10 H1).testBit k
      · simp
      · simp only [Bool.true_and]
        obtain ⟨hk, hu_k, hv_k, hadj_k⟩ := (maskOf10_testBit H1 k).mp hm
        have hpar_inv : ∀ x y : Fin 10, (e.symm x).val % 2 = (e.symm y).val % 2 ↔ x.val % 2 = y.val % 2 := by
          intro x y; simpa using (he.1 (e.symm x) (e.symm y)).symm
        have hpar_k : (chordsArr[k]!).1 % 2 ≠ (chordsArr[k]!).2 % 2 := by
          intro hpe
          exact hpar_H _ _ hadj_k ((hpar_inv ⟨(chordsArr[k]!).1, hu_k⟩ ⟨(chordsArr[k]!).2, hv_k⟩).mpr hpe)
        cases hev : evenMask.testBit k
        · rfl
        · exfalso
          have hdiv := ((chordsArr_bounds hk).2.2.2.2).mp hev
          have hlt := (chordsArr_bounds hk).1
          omega
    have hreg1 : IsRegularForExpansion H1 :=
      isRegular_of_submask_minReg hcyc1 hno9_1 hbipH1 ha_lt hb_lt (hmask1_eq ▸ hsub_mr)
    have he_inv : IsDihedralPerm e.symm := by
      refine ⟨fun u v => by simpa using (he.1 (e.symm u) (e.symm v)).symm,
              fun u v => by simpa using (he.2.1 (e.symm u) (e.symm v)).symm,
              fun u v => by simpa using (he.2.2.1 (e.symm u) (e.symm v)).symm,
              fun u v => by simpa using (he.2.2.2 (e.symm u) (e.symm v)).symm⟩
    exact isRegular_of_iso he_inv (pushGraphIso H e) (fun _ => rfl) hreg1

/-- **Two-Case `558`-Node Classification Theorem:** Every `C_9`-free `C_{10}` supergraph `H` is
    either `IsRegularForExpansion H`, OR dihedrally isomorphic to `lookupExc idx` (`idx < 538`). -/
theorem c10_classification {H : SimpleGraph (Fin 10)}
    (hcyc : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H)) :
    IsRegularForExpansion H ∨
    ∃ idx < 538, ∃ e : Equiv.Perm (Fin 10), IsDihedralPerm e ∧
      maskOf10 (H.comap e.symm) = lookupExc idx ∧
      (∀ i : Fin 10, (H.comap e.symm).Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
  by_cases hbip : (maskOf10 H &&& evenMask) = 0
  · -- Case 1: Bipartite — induct on `popc25 (maskOf10 H)`!
    have hbip_ind : ∀ (p : ℕ) (G : SimpleGraph (Fin 10)),
        (∀ i : Fin 10, G.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) →
        ¬ (cycleGraph 9 ⊑ G) →
        (maskOf10 G &&& evenMask) = 0 →
        popc25 (maskOf10 G) = p →
        IsRegularForExpansion G ∨
        ∃ idx < 58, ∃ e : Equiv.Perm (Fin 10), IsDihedralPerm e ∧
          maskOf10 (G.comap e.symm) = lookupExc idx ∧
          (∀ i : Fin 10, (G.comap e.symm).Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
      intro p
      induction p with
      | zero =>
        intro G hcycG _ _ hpop
        right
        refine ⟨0, by omega, Equiv.refl _, isDihedralPerm_refl, ?_, hcycG⟩
        have h0 : lookupExc 0 = 0 := by
          have hb := base_masks_verified
          simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1.1
        have hcomap : G.comap (Equiv.refl (Fin 10)).symm = G := rfl
        rw [hcomap, h0]
        apply Nat.eq_of_testBit_eq
        intro k; rw [Nat.zero_testBit]
        by_cases hk : k < 25
        · cases hb : (maskOf10 G).testBit k
          · rfl
          · exfalso; unfold popc25 at hpop
            rw [foldl_add_boole_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hpop
            exact (hpop (Finset.mem_range.mpr hk)) hb
        · exact maskOf10_testBit_false_of_ge G (by omega)
      | succ q ih =>
        intro G hcycG hno9G hbipG hpop
        have hnonempty : ((Finset.range 25).filter (fun k => (maskOf10 G).testBit k = true)).Nonempty := by
          rw [← Finset.card_pos]; unfold popc25 at hpop; rw [foldl_add_boole_range] at hpop; omega
        obtain ⟨c, hc_mem⟩ := hnonempty
        have hc : c < 25 := Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1
        have hc_bit : (maskOf10 G).testBit c = true := (Finset.mem_filter.mp hc_mem).2
        have hbc := chordsArr_bounds hc
        let G' : SimpleGraph (Fin 10) := {
          Adj := fun a b => G.Adj a b ∧ ¬ ((a.val = (chordsArr[c]!).1 ∧ b.val = (chordsArr[c]!).2) ∨
                                          (a.val = (chordsArr[c]!).2 ∧ b.val = (chordsArr[c]!).1))
          symm := ⟨fun a b h => ⟨h.1.symm, fun h' => h.2 (by tauto)⟩⟩
          loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩
        }
        have hG'le : G' ≤ G := fun _ _ h => h.1
        have hcycG' : ∀ i : Fin 10, G'.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
          intro i; refine ⟨hcycG i, ?_⟩
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp only at h2
          · by_cases hi : i.val + 1 < 10
            · rw [Nat.mod_eq_of_lt hi] at h2; omega
            · rw [show i.val + 1 = 10 by omega, Nat.mod_self] at h2; omega
          · by_cases hi : i.val + 1 < 10
            · rw [Nat.mod_eq_of_lt hi] at h2; omega
            · rw [show i.val + 1 = 10 by omega, Nat.mod_self] at h2; omega
        have hno9G' : ¬ (cycleGraph 9 ⊑ G') := fun ⟨cop⟩ =>
          hno9G ⟨⟨(SimpleGraph.Hom.ofLE hG'le).comp cop.toHom, cop.injective⟩⟩
        have hfilter_eq : (Finset.range 25).filter (fun k => (maskOf10 G').testBit k = true) =
            ((Finset.range 25).filter (fun k => (maskOf10 G).testBit k = true)).erase c := by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
          constructor
          · rintro ⟨hk, hbit'⟩
            obtain ⟨_, hu_k, hv_k, hadj'⟩ := (maskOf10_testBit G' k).mp hbit'
            refine ⟨?_, hk, (maskOf10_testBit G k).mpr ⟨hk, hu_k, hv_k, hadj'.1⟩⟩
            intro hkc; subst hkc; exact hadj'.2 (Or.inl ⟨rfl, rfl⟩)
          · rintro ⟨hne, hk, hbit⟩
            obtain ⟨_, hu_k, hv_k, hadj⟩ := (maskOf10_testBit G k).mp hbit
            refine ⟨hk, (maskOf10_testBit G' k).mpr ⟨hk, hu_k, hv_k, hadj, ?_⟩⟩
            have hbk := chordsArr_bounds hk
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hne (chordsArr_inj hk hc (Prod.ext h1 h2))
            · dsimp only at h1 h2; omega
        have hbipG' : (maskOf10 G' &&& evenMask) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.zero_testBit]
          cases hbit' : (maskOf10 G').testBit k
          · simp
          · obtain ⟨hk, hu_k, hv_k, hadj'⟩ := (maskOf10_testBit G' k).mp hbit'
            have hbit : (maskOf10 G).testBit k = true := (maskOf10_testBit G k).mpr ⟨hk, hu_k, hv_k, hadj'.1⟩
            have h0 := congrArg (fun x => x.testBit k) hbipG
            rw [Nat.testBit_and, hbit, Bool.true_and, Nat.zero_testBit] at h0
            simp [h0]
        have hpop' : popc25 (maskOf10 G') = q := by
          unfold popc25 at hpop ⊢; rw [foldl_add_boole_range] at hpop ⊢
          rw [hfilter_eq, Finset.card_erase_of_mem hc_mem]; omega
        rcases ih G' hcycG' hno9G' hbipG' hpop' with hreg' | ⟨idx, hidx58, e, he, hmask1', hcyc1'⟩
        · left
          -- Monotonicity of `IsRegularForExpansion` from bipartite `G' ≤ G` when `G` is ALSO bipartite!
          have hG_bip : ∀ u v : Fin 10, G.Adj u v → u.val % 2 ≠ v.val % 2 := by
            have hnoG : ∀ m : ℕ, 9 ≤ m → m < 10 → ¬ (cycleGraph m ⊑ G) := by
              intro m hm9 hm10; have h9 : m = 9 := by omega
              rwa [h9]
            have hst : ∀ a b : Fin 10, a.val < b.val → G.Adj a b → a.val % 2 ≠ b.val % 2 := by
              intro a b hab hadj
              rcases chord_dist_allowed (by omega : 10 ≤ 10) hcycG hnoG hab hadj with h1 | h9 | ⟨hlo, hhi⟩
              · omega
              · omega
              · obtain ⟨k, hk, hkeq⟩ := chordsArr_complete a.isLt b.isLt hab hlo hhi
                have hmk : (maskOf10 G).testBit k = true := by
                  rw [maskOf10_testBit]; refine ⟨hk, by simp [hkeq], by simp [hkeq], ?_⟩
                  rw [show (⟨(chordsArr[k]!).1, by simp [hkeq]⟩ : Fin 10) = a from Fin.ext (by simp [hkeq]),
                      show (⟨(chordsArr[k]!).2, by simp [hkeq]⟩ : Fin 10) = b from Fin.ext (by simp [hkeq])]
                  exact hadj
                have hev0 : evenMask.testBit k = false := by
                  have h0 := congrArg (fun x => x.testBit k) hbipG
                  rw [Nat.testBit_and, hmk, Bool.true_and, Nat.zero_testBit] at h0; exact h0
                have hiff := (chordsArr_bounds hk).2.2.2.2; rw [hkeq] at hiff
                intro heq; apply Bool.false_ne_true; rw [← hev0]; exact hiff.mpr (by omega)
            intro u v huv
            have hne : u.val ≠ v.val := fun h => G.ne_of_adj huv (Fin.ext h)
            by_cases hlt : u.val < v.val
            · exact hst u v hlt huv
            · exact Ne.symm (hst v u (by omega) huv.symm)
          have hlift : ∀ {k u v}, HasSimplePathOfLen G' k u v → HasSimplePathOfLen G k u v := by
            rintro k u v ⟨L, ⟨hnd, hch⟩, hlen, h0, hl⟩
            refine ⟨L, ⟨hnd, ?_⟩, hlen, h0, hl⟩
            rw [isChain_iff_getElem] at hch ⊢; exact fun i hi => hG'le (hch i hi)
          exact ⟨hG_bip,
            fun u v hne hp => ⟨hlift (hreg'.2.1 u v hne hp).1, hlift (hreg'.2.1 u v hne hp).2⟩,
            fun u v hp => ⟨hlift (hreg'.2.2 u v hp).1, hlift (hreg'.2.2 u v hp).2⟩⟩
        · rcases step_one_chord (by omega : idx < 538) hG'le hcycG hno9G he hmask1' hcyc1' hc
              (fun _ _ => Iff.rfl) hc_bit (fun _ => hbipG) with hreg | ⟨a, _, ha58, e', he', hm', hc'⟩
          · exact Or.inl hreg
          · exact Or.inr ⟨a, by simpa [hidx58] using ha58, e', he', hm', hc'⟩
    rcases hbip_ind (popc25 (maskOf10 H)) H hcyc hno9 hbip rfl with hreg | ⟨idx, hidx58, e, he, hm, hc⟩
    · exact Or.inl hreg
    · exact Or.inr ⟨idx, by omega, e, he, hm, hc⟩
  · -- Case 2: Non-bipartite — induct on `popc25 (maskOf10 H) - 1`, keeping one even chord fixed!
    have hnb_ind : ∀ (p : ℕ) (G : SimpleGraph (Fin 10)),
        (∀ i : Fin 10, G.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) →
        ¬ (cycleGraph 9 ⊑ G) →
        (maskOf10 G &&& evenMask) ≠ 0 →
        popc25 (maskOf10 G) = p + 1 →
        ∃ idx < 538, 58 ≤ idx ∧ ∃ e : Equiv.Perm (Fin 10), IsDihedralPerm e ∧
          maskOf10 (G.comap e.symm) = lookupExc idx ∧
          (∀ i : Fin 10, (G.comap e.symm).Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
      intro p
      induction p with
      | zero =>
        intro G hcycG _ hnbG hpop
        -- Exactly 1 chord, and it is even (`c0`)! Map directly to `lookupExc 58` via `singleEvenOrbit_valid`!
        have hex_ev : ∃ c0 < 25, (maskOf10 G).testBit c0 = true ∧ evenMask.testBit c0 = true := by
          by_contra hall; push Not at hall
          apply hnbG
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 25
          · cases hm : (maskOf10 G).testBit k
            · simp
            · have hev := hall k hk hm
              cases he : evenMask.testBit k
              · simp
              · exact False.elim (hev he)
          · rw [maskOf10_testBit_false_of_ge G (by omega)]; simp
        obtain ⟨c0, hc0, hc0_m, hc0_ev⟩ := hex_ev
        have hmask_eq : maskOf10 G = 1 <<< c0 := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hkc0 : k = c0
          · subst k; rw [hc0_m, testBit_one_shiftLeft_self]
          · have hfalse : (1 <<< c0).testBit k = false := by
              rw [Nat.testBit_shiftLeft]
              by_cases hle : c0 ≤ k
              · simp only [hle, decide_true, Bool.true_and]
                cases hs : (1 : Nat).testBit (k - c0)
                · rfl
                · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hs; omega
              · simp [hle]
            rw [hfalse]
            by_cases hk : k < 25
            · cases hm : (maskOf10 G).testBit k
              · rfl
              · exfalso
                unfold popc25 at hpop; rw [foldl_add_boole_range] at hpop
                have h2 : ({c0, k} : Finset ℕ) ⊆ (Finset.range 25).filter (fun j => (maskOf10 G).testBit j = true) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc0, hc0_m⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hm⟩
                have hcard := Finset.card_le_card h2
                rw [Finset.card_pair (Ne.symm hkc0)] at hcard; omega
            · exact maskOf10_testBit_false_of_ge G (by omega)
        have horb := singleEvenOrbit_valid
        simp only [singleEvenOrbitBool, List.all_eq_true, List.mem_range] at horb
        have hc0_orb := horb c0 hc0
        rw [hc0_ev, if_pos rfl, List.any_eq_true] at hc0_orb
        obtain ⟨d, hd_mem, hd_eq⟩ := hc0_orb
        have hd : d < 20 := List.mem_range.mp hd_mem
        have happly : applyD (1 <<< c0) d = lookupExc 58 := beq_iff_eq.mp hd_eq
        set r := (dParamsArr[d]!).1
        set fl := (dParamsArr[d]!).2
        refine ⟨58, by omega, by omega, dPerm 10 (by omega) r fl, isDihedralPerm_dPerm r fl, ?_, ?_⟩
        · rw [← applyD_maskOf10 G hd, hmask_eq, happly]
        · exact dPerm_preserves_cycle (by omega) r fl hcycG
      | succ q ih =>
        intro G hcycG hno9G hnbG hpop
        -- Pick an even chord `c0` in `G` AND another distinct chord `c ≠ c0` in `G` (since `popc = q + 2 ≥ 2`)!
        have hex_ev : ∃ c0 < 25, (maskOf10 G).testBit c0 = true ∧ evenMask.testBit c0 = true := by
          by_contra hall; push Not at hall; apply hnbG
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 25
          · cases hm : (maskOf10 G).testBit k
            · simp
            · cases he : evenMask.testBit k
              · simp
              · exact False.elim (hall k hk hm he)
          · rw [maskOf10_testBit_false_of_ge G (by omega)]; simp
        obtain ⟨c0, hc0, hc0_m, hc0_ev⟩ := hex_ev
        let F := (Finset.range 25).filter (fun k => (maskOf10 G).testBit k = true)
        have hFcard : F.card = q + 2 := by unfold popc25 at hpop; rw [foldl_add_boole_range] at hpop; exact hpop
        have hc0F : c0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc0, hc0_m⟩
        have hFer_pos : 0 < (F.erase c0).card := by rw [Finset.card_erase_of_mem hc0F, hFcard]; omega
        obtain ⟨c, hc_er⟩ := Finset.card_pos.mp hFer_pos
        have hcc0 : c ≠ c0 := (Finset.mem_erase.mp hc_er).1
        have hcF : c ∈ F := (Finset.mem_erase.mp hc_er).2
        have hc : c < 25 := Finset.mem_range.mp (Finset.mem_filter.mp hcF).1
        have hc_bit : (maskOf10 G).testBit c = true := (Finset.mem_filter.mp hcF).2
        have hbc := chordsArr_bounds hc
        let G' : SimpleGraph (Fin 10) := {
          Adj := fun a b => G.Adj a b ∧ ¬ ((a.val = (chordsArr[c]!).1 ∧ b.val = (chordsArr[c]!).2) ∨
                                          (a.val = (chordsArr[c]!).2 ∧ b.val = (chordsArr[c]!).1))
          symm := ⟨fun a b h => ⟨h.1.symm, fun h' => h.2 (by tauto)⟩⟩
          loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩
        }
        have hG'le : G' ≤ G := fun _ _ h => h.1
        have hcycG' : ∀ i : Fin 10, G'.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
          intro i; refine ⟨hcycG i, ?_⟩
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp only at h2
          · by_cases hi : i.val + 1 < 10
            · rw [Nat.mod_eq_of_lt hi] at h2; omega
            · rw [show i.val + 1 = 10 by omega, Nat.mod_self] at h2; omega
          · by_cases hi : i.val + 1 < 10
            · rw [Nat.mod_eq_of_lt hi] at h2; omega
            · rw [show i.val + 1 = 10 by omega, Nat.mod_self] at h2; omega
        have hno9G' : ¬ (cycleGraph 9 ⊑ G') := fun ⟨cop⟩ =>
          hno9G ⟨⟨(SimpleGraph.Hom.ofLE hG'le).comp cop.toHom, cop.injective⟩⟩
        have hfilter_eq : (Finset.range 25).filter (fun k => (maskOf10 G').testBit k = true) = F.erase c := by
          ext k; simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
          constructor
          · rintro ⟨hk, hbit'⟩
            obtain ⟨_, hu_k, hv_k, hadj'⟩ := (maskOf10_testBit G' k).mp hbit'
            refine ⟨?_, hk, (maskOf10_testBit G k).mpr ⟨hk, hu_k, hv_k, hadj'.1⟩⟩
            intro hkc; subst hkc; exact hadj'.2 (Or.inl ⟨rfl, rfl⟩)
          · rintro ⟨hne, hk, hbit⟩
            obtain ⟨_, hu_k, hv_k, hadj⟩ := (maskOf10_testBit G k).mp hbit
            refine ⟨hk, (maskOf10_testBit G' k).mpr ⟨hk, hu_k, hv_k, hadj, ?_⟩⟩
            have hbk := chordsArr_bounds hk
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hne (chordsArr_inj hk hc (Prod.ext h1 h2))
            · dsimp only at h1 h2; omega
        have hnbG' : (maskOf10 G' &&& evenMask) ≠ 0 := by
          intro h0
          have hc0_in' : c0 ∈ (Finset.range 25).filter (fun k => (maskOf10 G').testBit k = true) := by
            rw [hfilter_eq]; exact Finset.mem_erase.mpr ⟨Ne.symm hcc0, hc0F⟩
          have hc0_bit' : (maskOf10 G').testBit c0 = true := (Finset.mem_filter.mp hc0_in').2
          have hbit0 := congrArg (fun x => x.testBit c0) h0
          rw [Nat.testBit_and, hc0_bit', hc0_ev, Bool.true_and, Nat.zero_testBit] at hbit0
          exact Bool.false_ne_true hbit0.symm
        have hpop' : popc25 (maskOf10 G') = q + 1 := by
          unfold popc25; rw [foldl_add_boole_range, hfilter_eq, Finset.card_erase_of_mem hcF, hFcard]; omega
        obtain ⟨idx, hidx538, hidx58, e, he, hmask1', hcyc1'⟩ := ih G' hcycG' hno9G' hnbG' hpop'
        rcases step_one_chord hidx538 hG'le hcycG hno9G he hmask1' hcyc1' hc
            (fun _ _ => Iff.rfl) hc_bit (fun hlt => by omega) with hreg | ⟨a, ha538, ha_side, e', he', hm', hc'⟩
        · exfalso
          obtain ⟨_, hu0, hv0, hadj0⟩ := (maskOf10_testBit G c0).mp hc0_m
          have hpar0 := ((chordsArr_bounds hc0).2.2.2.2).mp hc0_ev
          have hlt0 := (chordsArr_bounds hc0).1
          exact hreg.1 _ _ hadj0 (by dsimp only; omega)
        · have ha58 : 58 ≤ a := by simpa [show ¬ (idx < 58) by omega] using ha_side
          exact ⟨a, ha538, ha58, e', he', hm', hc'⟩
    -- Non-bipartite implies `popc25 ≥ 1`
    have hpop_pos : 1 ≤ popc25 (maskOf10 H) := by
      by_contra h0; push Not at h0
      have hpop0 : popc25 (maskOf10 H) = 0 := by omega
      apply hbip
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k < 25
      · unfold popc25 at hpop0
        rw [foldl_add_boole_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hpop0
        cases hm : (maskOf10 H).testBit k
        · simp
        · exact False.elim ((hpop0 (Finset.mem_range.mpr hk)) hm)
      · rw [maskOf10_testBit_false_of_ge H (by omega)]; simp
    obtain ⟨idx, hidx538, _, e, he, hm, hc⟩ :=
      hnb_ind (popc25 (maskOf10 H) - 1) H hcyc hno9 hbip (by omega)
    exact Or.inr ⟨idx, hidx538, e, he, hm, hc⟩

end R3C9C10Bridge
