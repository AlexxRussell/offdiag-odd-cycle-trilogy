module

public import Mathlib
public import OffDiagTrilogy.CertSoundnessBase
public import OffDiagTrilogy.ChordTableBridge
public import OffDiagTrilogy.C10CertCommon
public import OffDiagTrilogy.C10CertAll
public import OffDiagTrilogy.C10CertBridge

@[expose] public section

/-!
# Soundness Bridge Part 2: Extracting Certificates A–E & Dihedral Transport (`C10CertBridgeAE.lean`)

Proves `c10_certificates_AE` on ANY `H : SimpleGraph (Fin 10)` containing `cycleGraph 10`
with `¬ (cycleGraph 9 ⊑ H)`, strictly using `[propext, Classical.choice, Quot.sound]`.
-/

namespace R3C9C10Bridge

open SimpleGraph R3C9CertBase R3C9ChordBridge R3C9C10Cert

/-! ## 1. Bitmask Bijection for Subsets of `Fin 10` -/

def maskOfSet (S : Finset (Fin 10)) : Nat :=
  (List.range 10).foldl (fun acc i =>
    if h : i < 10 then if (⟨i, h⟩ : Fin 10) ∈ S then acc ||| (1 <<< i) else acc else acc) 0

def setOfMask (m : Nat) : Finset (Fin 10) :=
  Finset.univ.filter (fun i : Fin 10 => m.testBit i.val = true)

lemma lt_1024_of_testBit_false {m : Nat} (h : ∀ k ≥ 10, m.testBit k = false) : m < 1024 := by
  have hdiv0 : m / 2 ^ 10 = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.add_comm]
    exact h (10 + j) (by omega)
  have hdm := Nat.div_add_mod m (2 ^ 10)
  have hmod := Nat.mod_lt m (by decide : 0 < 2 ^ 10)
  rw [hdiv0] at hdm
  norm_num at hdm hmod ⊢
  omega

lemma testBit_false_of_lt_1024 {m : Nat} (hm : m < 1024) {k : Nat} (hk : 10 ≤ k) :
    m.testBit k = false := by
  have hdiv : m / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hm (by
    have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    norm_num at this ⊢; exact this))
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl

lemma maskOfSet_testBit (S : Finset (Fin 10)) (k : Nat) :
    (maskOfSet S).testBit k = true ↔ ∃ hk : k < 10, ⟨k, hk⟩ ∈ S := by
  unfold maskOfSet
  let p : ℕ → Bool := fun i => if h : i < 10 then decide ((⟨i, h⟩ : Fin 10) ∈ S) else false
  have hfold :
      (List.range 10).foldl (fun acc i =>
        if h : i < 10 then if (⟨i, h⟩ : Fin 10) ∈ S then acc ||| (1 <<< i) else acc else acc) 0 =
      (List.range 10).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0 := by
    congr 1; funext acc i; dsimp only [p]; split_ifs <;> simp_all
  rw [hfold, foldl_or_if_testBit_range]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, hpi, hbit⟩
    rw [Nat.testBit_shiftLeft] at hbit
    have hik : i = k := by
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, Bool.and_eq_true] at hbit
      omega
    subst hik
    dsimp only [p] at hpi
    simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hpi
    exact ⟨hi, hpi⟩
  · rintro ⟨hk, hmem⟩
    refine ⟨k, hk, ?_, testBit_one_shiftLeft_self k⟩
    dsimp only [p]; simp [hk, hmem]

lemma maskOfSet_testBit_fin (S : Finset (Fin 10)) (u : Fin 10) :
    (maskOfSet S).testBit u.val = true ↔ u ∈ S := by
  rw [maskOfSet_testBit]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.isLt, h⟩⟩

lemma maskOfSet_lt (S : Finset (Fin 10)) : maskOfSet S < 1024 := by
  apply lt_1024_of_testBit_false
  intro k hk
  cases hb : (maskOfSet S).testBit k
  · rfl
  · obtain ⟨hlt, _⟩ := (maskOfSet_testBit S k).mp hb; omega

lemma setOfMask_maskOfSet (S : Finset (Fin 10)) : setOfMask (maskOfSet S) = S := by
  ext u; simp [setOfMask, maskOfSet_testBit_fin]

lemma maskOfSet_setOfMask {m : Nat} (hm : m < 1024) : maskOfSet (setOfMask m) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  apply Bool.eq_iff_iff.mpr
  rw [maskOfSet_testBit]
  by_cases hk : k < 10
  · simp [setOfMask, hk]
  · rw [testBit_false_of_lt_1024 hm (by omega)]
    simp [hk]

lemma popc10_eq_card (m : Nat) : popc10 m = (setOfMask m).card := by
  unfold popc10
  rw [foldl_add_boole_range]
  refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro u hu; exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (Finset.mem_filter.mp hu).2⟩, Fin.ext rfl⟩

lemma popc10_maskOfSet (S : Finset (Fin 10)) : popc10 (maskOfSet S) = S.card := by
  rw [popc10_eq_card, setOfMask_maskOfSet]

lemma p0_testBit : ∀ i < 10, P0.testBit i = decide (i % 2 = 0) := by
  have hs := s3Lists_valid
  simp only [s3ListsValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
  intro i hi; exact (hs.1.1.2 i hi).1

lemma p1_testBit : ∀ i < 10, P1.testBit i = decide (i % 2 = 1) := by
  have hs := s3Lists_valid
  simp only [s3ListsValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
  intro i hi; exact (hs.1.1.2 i hi).2

lemma setOfMask_P0 : setOfMask P0 = EvenPart := by
  ext u; simp [setOfMask, EvenPart, p0_testBit u.val u.isLt]

lemma setOfMask_P1 : setOfMask P1 = OddPart := by
  ext u; simp [setOfMask, OddPart, p1_testBit u.val u.isLt]

lemma maskOfSet_and_P0 (S : Finset (Fin 10)) : (maskOfSet S &&& P0) = maskOfSet S ↔ S ⊆ EvenPart := by
  constructor
  · intro h u hu
    have hb := congrArg (fun x => x.testBit u.val) h
    have hsu : (maskOfSet S).testBit u.val = true := (maskOfSet_testBit_fin S u).mpr hu
    rw [Nat.testBit_and, hsu, Bool.true_and, p0_testBit u.val u.isLt, decide_eq_true_eq] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  · intro hsub
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases hb : (maskOfSet S).testBit k
    · simp
    · obtain ⟨hk, hmem⟩ := (maskOfSet_testBit S k).mp hb
      have hev := (Finset.mem_filter.mp (hsub hmem)).2
      rw [p0_testBit k hk, decide_eq_true hev, Bool.and_true]

lemma maskOfSet_and_P1 (S : Finset (Fin 10)) : (maskOfSet S &&& P1) = maskOfSet S ↔ S ⊆ OddPart := by
  constructor
  · intro h u hu
    have hb := congrArg (fun x => x.testBit u.val) h
    have hsu : (maskOfSet S).testBit u.val = true := (maskOfSet_testBit_fin S u).mpr hu
    rw [Nat.testBit_and, hsu, Bool.true_and, p1_testBit u.val u.isLt, decide_eq_true_eq] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  · intro hsub
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases hb : (maskOfSet S).testBit k
    · simp
    · obtain ⟨hk, hmem⟩ := (maskOfSet_testBit S k).mp hb
      have hodd := (Finset.mem_filter.mp (hsub hmem)).2
      rw [p1_testBit k hk, decide_eq_true hodd, Bool.and_true]

lemma setOfMask_sub_EvenPart {m : Nat} (h : (m &&& P0) = m) : setOfMask m ⊆ EvenPart := by
  intro u hu
  have hmu : m.testBit u.val = true := (Finset.mem_filter.mp hu).2
  have hb := congrArg (fun x => x.testBit u.val) h
  rw [Nat.testBit_and, hmu, Bool.true_and, p0_testBit u.val u.isLt, decide_eq_true_eq] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

lemma setOfMask_sub_OddPart {m : Nat} (h : (m &&& P1) = m) : setOfMask m ⊆ OddPart := by
  intro u hu
  have hmu : m.testBit u.val = true := (Finset.mem_filter.mp hu).2
  have hb := congrArg (fun x => x.testBit u.val) h
  rw [Nat.testBit_and, hmu, Bool.true_and, p1_testBit u.val u.isLt, decide_eq_true_eq] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

lemma isPure_maskOfSet (S : Finset (Fin 10)) : isPure (maskOfSet S) = true ↔ IsPureMask S := by
  unfold isPure IsPureMask
  simp only [Bool.or_eq_true, beq_iff_eq, maskOfSet_and_P0, maskOfSet_and_P1]

lemma isStep3FreeMask_maskOfSet (S : Finset (Fin 10)) :
    isStep3FreeMask (maskOfSet S) = true ↔ IsStep3Free S := by
  unfold isStep3FreeMask IsStep3Free
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h u hu v hv
    have h1 := h u.val u.isLt
    rw [(maskOfSet_testBit_fin S u).mpr hu, if_pos rfl, List.all_eq_true] at h1
    have h2 := h1 v.val (List.mem_range.mpr v.isLt)
    rw [(maskOfSet_testBit_fin S v).mpr hv, if_pos rfl] at h2
    exact bne_iff_ne.mp h2
  · intro h u hu
    cases hbu : (maskOfSet S).testBit u
    · simp
    · rw [if_pos rfl, List.all_eq_true]
      intro v hv
      have hv10 : v < 10 := List.mem_range.mp hv
      cases hbv : (maskOfSet S).testBit v
      · simp
      · rw [if_pos rfl, bne_iff_ne]
        exact h ⟨u, hu⟩ ((maskOfSet_testBit_fin S ⟨u, hu⟩).mp hbu)
                ⟨v, hv10⟩ ((maskOfSet_testBit_fin S ⟨v, hv10⟩).mp hbv)

lemma isIndepOn_sound {H1 : SimpleGraph (Fin 10)}
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1)) {m : Nat}
    (hind : isIndepOn (adjNat (maskOf10 H1)) m = true) :
    ∀ u ∈ setOfMask m, ∀ v ∈ setOfMask m, ¬ H1.Adj u v := by
  unfold isIndepOn at hind
  simp only [List.all_eq_true, List.mem_range] at hind
  intro u hu v hv hadj
  have hmu : m.testBit u.val = true := (Finset.mem_filter.mp hu).2
  have hmv : m.testBit v.val = true := (Finset.mem_filter.mp hv).2
  have h1 := hind u.val u.isLt
  rw [hmu, if_pos rfl, List.all_eq_true] at h1
  have h2 := h1 v.val (List.mem_range.mpr v.isLt)
  rw [hmv, if_pos rfl, Bool.not_eq_true'] at h2
  have hbit := (adjNat_testBit_iff hcyc1 hno9_1 u v).mpr hadj
  exact Bool.false_ne_true (h2.symm.trans hbit)

/-! ## 2. Step-3-Free Table Membership & Witness Soundness -/

lemma s3_4_find {S : Finset (Fin 10)} (hs3 : IsStep3Free S) (hc : S.card = 4) :
    ∃ si < 25, s3_4[si]! = maskOfSet S ∧ lookupS34_3 si = maskOfSet S := by
  have hv := s3Lists_valid
  simp only [s3ListsValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hv
  have hlen4 : s3_4.length = 25 := hv.1.1.1.1.1.1.1.1.1.1.1.1
  have h1024 := hv.1.1.1.1.1.1.2 (maskOfSet S) (maskOfSet_lt S)
  rw [(isStep3FreeMask_maskOfSet S).mpr hs3, if_pos rfl] at h1024
  have hpop : popc10 (maskOfSet S) = 4 := by rw [popc10_maskOfSet, hc]
  rw [hpop] at h1024
  simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1024
  obtain ⟨m, hm_mem, rfl⟩ := h1024
  obtain ⟨si, hsi, hget⟩ := List.mem_iff_getElem.mp hm_mem
  have hsi25 : si < 25 := hlen4 ▸ hsi
  have hget! : s3_4[si]! = s3_4[si]'hsi := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hsi]
  have hlook := hv.1.1.1.1.1.1.1.1.1.2 si hsi25
  have harr : s3_4.toArray[si]! = s3_4[si]! := by simp
  refine ⟨si, hsi25, hget!.trans hget, hlook.trans (harr.trans (hget!.trans hget))⟩

lemma s3_3_find {S : Finset (Fin 10)} (hs3 : IsStep3Free S) (hc : S.card = 3) :
    ∃ ti < 50, s3_3[ti]! = maskOfSet S ∧ lookupS34_3 (25 + ti) = maskOfSet S ∧ lookupS33 ti = maskOfSet S := by
  have hv := s3Lists_valid
  simp only [s3ListsValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hv
  have hlen3 : s3_3.length = 50 := hv.1.1.1.1.1.1.1.1.1.1.1.2
  have h1024 := hv.1.1.1.1.1.1.2 (maskOfSet S) (maskOfSet_lt S)
  rw [(isStep3FreeMask_maskOfSet S).mpr hs3, if_pos rfl] at h1024
  have hpop : popc10 (maskOfSet S) = 3 := by rw [popc10_maskOfSet, hc]
  rw [hpop] at h1024
  have h34 : ¬ ((3 : Nat) = 4) := by omega
  simp only [h34, ↓reduceIte, List.any_eq_true, beq_iff_eq] at h1024
  obtain ⟨m, hm_mem, rfl⟩ := h1024
  obtain ⟨ti, hti, hget⟩ := List.mem_iff_getElem.mp hm_mem
  have hti50 : ti < 50 := hlen3 ▸ hti
  have hget! : s3_3[ti]! = s3_3[ti]'hti := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hti]
  have hlook := hv.1.1.1.1.1.1.1.1.2 ti hti50
  have harr : s3_3.toArray[ti]! = s3_3[ti]! := by simp
  refine ⟨ti, hti50, hget!.trans hget,
    hlook.1.trans (harr.trans (hget!.trans hget)),
    hlook.2.trans (harr.trans (hget!.trans hget))⟩

lemma s3_2_find {S : Finset (Fin 10)} (hs3 : IsStep3Free S) (hc : S.card = 2) :
    ∃ zi < 35, s3_2[zi]! = maskOfSet S := by
  have hv := s3Lists_valid
  simp only [s3ListsValidBool, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hv
  have hlen2 : s3_2.length = 35 := hv.1.1.1.1.1.1.1.1.1.1.2
  have h1024 := hv.1.1.1.1.1.1.2 (maskOfSet S) (maskOfSet_lt S)
  rw [(isStep3FreeMask_maskOfSet S).mpr hs3, if_pos rfl] at h1024
  have hpop : popc10 (maskOfSet S) = 2 := by rw [popc10_maskOfSet, hc]
  rw [hpop] at h1024
  have h24 : ¬ ((2 : Nat) = 4) := by omega
  have h23 : ¬ ((2 : Nat) = 3) := by omega
  simp only [h24, h23, ↓reduceIte, List.any_eq_true, beq_iff_eq] at h1024
  obtain ⟨m, hm_mem, rfl⟩ := h1024
  obtain ⟨zi, hzi, hget⟩ := List.mem_iff_getElem.mp hm_mem
  have hzi35 : zi < 35 := hlen2 ▸ hzi
  have hget! : s3_2[zi]! = s3_2[zi]'hzi := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hzi]
  exact ⟨zi, hzi35, hget!.trans hget⟩

lemma checkMaskWit_sound {H1 : SimpleGraph (Fin 10)} [DecidableRel H1.Adj]
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1)) {S : Finset (Fin 10)} {kd vo pw : Nat}
    (hw : checkMaskWit (adjNat (maskOf10 H1)) (maskOfSet S) S.card kd vo pw = true) :
    ¬ IsAdmissibleMask H1 S := by
  intro hadm
  unfold checkMaskWit at hw
  have hadj_snd : ∀ a b : Fin 10, (adjNat (maskOf10 H1)).testBit (10 * a.val + b.val) = true → H1.Adj a b :=
    fun a b h => (adjNat_testBit_iff hcyc1 hno9_1 a b).mp h
  by_cases hk1 : kd = 1
  · simp only [hk1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hw
    obtain ⟨⟨⟨hne, hb0⟩, hbEnd⟩, hp7⟩ := hw
    rw [c10_path_eq] at hp7
    obtain ⟨hu0, L, hP, hlen, h0, hl⟩ := checkPathN_sound hadj_snd hp7
    set u0 : Fin 10 := ⟨pw &&& 15, hu0⟩
    set uEnd : Fin 10 := L[7]'(by omega)
    have hu0_S : u0 ∈ S := (maskOfSet_testBit_fin S u0).mp hb0
    have huEnd_S : uEnd ∈ S := (maskOfSet_testBit_fin S uEnd).mp (by simpa [uEnd, hl] using hbEnd)
    have hne_fin : u0 ≠ uEnd := by
      intro h; apply hne
      have := congrArg Fin.val h; dsimp [u0, uEnd] at this; rw [hl] at this; exact this
    exact hadm.2.1 u0 hu0_S uEnd huEnd_S hne_fin ⟨L, hP, hlen, h0, rfl⟩
  · have hbf1 : (kd == 1) = false := by simp [hk1]
    simp only [hbf1, Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hk2 : kd = 2
    · simp only [hk2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw
      obtain ⟨⟨⟨⟨⟨hne, hb0⟩, hbEnd⟩, hvom_lt⟩, hdeg⟩, hp8⟩ := hw
      rw [c10_path8Omit_eq] at hp8
      obtain ⟨hu0, L, hP, hlen, hno_vo, h0, hl⟩ := checkPath8OmitN_sound hadj_snd hp8
      set vOm : Fin 10 := ⟨vo, hvom_lt⟩
      set u0 : Fin 10 := ⟨pw &&& 15, hu0⟩
      set uEnd : Fin 10 := L[8]'(by omega)
      have hu0_S : u0 ∈ S := (maskOfSet_testBit_fin S u0).mp hb0
      have huEnd_S : uEnd ∈ S := (maskOfSet_testBit_fin S uEnd).mp (by simpa [uEnd, hl] using hbEnd)
      have hne_fin : u0 ≠ uEnd := by
        intro h; apply hne
        have := congrArg Fin.val h; dsimp [u0, uEnd] at this; rw [hl] at this; exact this
      have hdeg_lt : H1.degree vOm < S.card - (if vOm ∈ S then 1 else 0) := by
        rw [← degOf_eq_degree hcyc1 hno9_1 vOm]
        by_cases hm : vOm ∈ S
        · have hb : (maskOfSet S).testBit vo = true := (maskOfSet_testBit_fin S vOm).mpr hm
          simpa [hm, hb] using hdeg
        · have hb : (maskOfSet S).testBit vo = false := by
            cases h : (maskOfSet S).testBit vo
            · rfl
            · exact False.elim (hm ((maskOfSet_testBit_fin S vOm).mp h))
          simpa [hm, hb] using hdeg
      exact hadm.2.2 vOm hdeg_lt u0 hu0_S uEnd huEnd_S hne_fin
        ⟨L, hP, hlen, fun w hw hEq => hno_vo w hw (congrArg Fin.val hEq), h0, rfl⟩
    · simp [hk2] at hw

lemma checkStList_collectAdm {adj sz : Nat} :
    ∀ (k0 : Nat) (sms : List Nat) (sts : List (Nat × Nat × Nat)),
      checkStList adj sz sms sts = true →
      ∀ i < sms.length, (∀ kd vo pw, checkMaskWit adj sms[i]! sz kd vo pw = false) →
        (k0 + i, sms[i]!) ∈ collectAdmIdx k0 sms sts := by
  intro k0 sms
  induction sms generalizing k0 with
  | nil => intro _ _ i hi; simp at hi
  | cons sm rest ih =>
    intro sts hchk i hi hno
    cases sts with
    | nil => simp [checkStList] at hchk
    | cons st trest =>
      rcases st with ⟨kd, vo, pw⟩
      simp only [checkStList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero] at hno ⊢
        have hkd0 : kd = 0 := by
          rcases hchk.1 with h0 | hw
          · exact h0
          · exact False.elim (Bool.false_ne_true ((hno kd vo pw).symm.trans hw))
        simp [collectAdmIdx, hkd0]
      | succ j =>
        simp only [List.length_cons] at hi
        have hno' : ∀ kd' vo' pw', checkMaskWit adj rest[j]! sz kd' vo' pw' = false := by
          intro kd' vo' pw'; simpa [List.getElem!_cons_succ] using hno kd' vo' pw'
        have hrec := ih (k0 + 1) trest hchk.2 j (by omega) hno'
        simp only [collectAdmIdx]
        split_ifs
        · exact List.mem_cons_of_mem _ (by simpa [Nat.add_assoc, Nat.add_comm 1 j, List.getElem!_cons_succ] using hrec)
        · simpa [Nat.add_assoc, Nat.add_comm 1 j, List.getElem!_cons_succ] using hrec

lemma buildIncompBits_testBit :
    ∀ (incomp : List (Nat × Nat × Nat)) (acc b : Nat),
      (buildIncompBits incomp acc).testBit b = true ↔
        acc.testBit b = true ∨ ∃ si ti pw, (si, ti, pw) ∈ incomp ∧ 50 * si + ti = b := by
  intro incomp
  induction incomp with
  | nil => intro acc b; simp [buildIncompBits]
  | cons hd tl ih =>
    intro acc b
    rcases hd with ⟨si0, ti0, pw0⟩
    simp only [buildIncompBits]
    rw [ih]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
    constructor
    · rintro ((ha | ⟨h1, h2⟩) | ⟨si, ti, pw, hm, heq⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨si0, ti0, pw0, List.mem_cons_self, by omega⟩
      · exact Or.inr ⟨si, ti, pw, List.mem_cons_of_mem _ hm, heq⟩
    · rintro (ha | ⟨si, ti, pw, hm, heq⟩)
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hm with hhead | htail
        · rcases hhead with ⟨rfl, rfl, rfl⟩
          exact Or.inl (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr ⟨si, ti, pw, htail, heq⟩

lemma checkIncompList_mem {adj : Nat} :
    ∀ {incomp : List (Nat × Nat × Nat)},
      checkIncompList adj incomp = true →
      ∀ {si ti pw : Nat}, (si, ti, pw) ∈ incomp →
        si < 75 ∧ ti < 50 ∧ checkCompatC9 adj (lookupS34_3 si) (lookupS33 ti) pw = true := by
  intro incomp
  induction incomp with
  | nil => intro _ _ _ _ h; cases h
  | cons hd tl ih =>
    intro hchk si ti pw hm
    rcases hd with ⟨si0, ti0, pw0⟩
    simp only [checkIncompList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.mem_cons.mp hm with hhead | htail
    · rcases hhead with ⟨rfl, rfl, rfl⟩; exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩
    · exact ih hchk.2 htail

lemma incompBits_false_of_compat {H1 : SimpleGraph (Fin 10)}
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1)) {incomp : List (Nat × Nat × Nat)}
    (hinc : checkIncompList (adjNat (maskOf10 H1)) incomp = true)
    {S T : Finset (Fin 10)} {si ti : Nat} (hsi : si < 75) (hti : ti < 50)
    (hS : lookupS34_3 si = maskOfSet S) (hT : lookupS33 ti = maskOfSet T)
    (hcompat : IsCompatible H1 S T) :
    (buildIncompBits incomp 0).testBit (50 * si + ti) = false := by
  cases hb : (buildIncompBits incomp 0).testBit (50 * si + ti)
  · rfl
  · exfalso
    rw [buildIncompBits_testBit] at hb
    rcases hb with h0 | ⟨si', ti', pw, hmem, heq⟩
    · simp at h0
    · obtain ⟨_, hti', hc9⟩ := checkIncompList_mem hinc hmem
      have hsi_eq : si' = si := by omega
      have hti_eq : ti' = ti := by omega
      subst hsi_eq; subst hti_eq
      rw [hS, hT, c10_compatC9_eq] at hc9
      exact hcompat (checkCompatC9N_sound
        (fun a b h => (adjNat_testBit_iff hcyc1 hno9_1 a b).mp h)
        (fun a h => (maskOfSet_testBit_fin S a).mp h)
        (fun a h => (maskOfSet_testBit_fin T a).mp h) hc9)

lemma checkSt2List_sound {H1 : SimpleGraph (Fin 10)} [DecidableRel H1.Adj]
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1)) {st2 : List (Nat × Nat × Nat)}
    (hst2 : checkSt2List (adjNat (maskOf10 H1)) s3_2 st2 = true)
    {S : Finset (Fin 10)} (hadm : IsAdmissibleMask H1 S) (hc2 : S.card = 2) :
    (IsPureMask S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ HasSimplePathOfLen H1 6 u v) ∧
    (¬ IsPureMask S → maskOfSet S ∈ collectMix2 s3_2 st2) := by
  have hgen : ∀ (sms : List Nat) (sts : List (Nat × Nat × Nat)),
      checkSt2List (adjNat (maskOf10 H1)) sms sts = true →
      maskOfSet S ∈ sms →
      (IsPureMask S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ HasSimplePathOfLen H1 6 u v) ∧
      (¬ IsPureMask S → maskOfSet S ∈ collectMix2 sms sts) := by
    intro sms
    induction sms with
    | nil => intro _ _ h; cases h
    | cons sm rest ih =>
      intro sts hchk hmem
      cases sts with
      | nil => simp [checkSt2List] at hchk
      | cons st trest =>
        rcases st with ⟨kd, vo, pw⟩
        simp only [checkSt2List, Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hmem with hhead | htail
        · subst hhead
          have hok := hchk.1
          by_cases hk12 : kd = 1 ∨ kd = 2
          · have hb12 : (kd == 1 || kd == 2) = true := by rcases hk12 with rfl | rfl <;> decide
            rw [if_pos hb12] at hok
            rw [← hc2] at hok
            exact False.elim (checkMaskWit_sound hcyc1 hno9_1 hok hadm)
          · have hb12 : (kd == 1 || kd == 2) = false := by
              cases h1 : (kd == 1) <;> cases h2 : (kd == 2) <;> simp_all
            rw [if_neg (by rw [hb12]; exact Bool.false_ne_true)] at hok
            by_cases hk3 : kd = 3
            · rw [if_pos (beq_iff_eq.mpr hk3)] at hok
              simp only [Bool.and_eq_true, bne_iff_ne] at hok
              obtain ⟨⟨⟨⟨hpure, hne⟩, hb0⟩, hbEnd⟩, hp6⟩ := hok
              rw [c10_path_eq] at hp6
              have hadj_snd : ∀ a b : Fin 10, (adjNat (maskOf10 H1)).testBit (10 * a.val + b.val) = true → H1.Adj a b :=
                fun a b h => (adjNat_testBit_iff hcyc1 hno9_1 a b).mp h
              obtain ⟨hu0, L, hP, hlen, h0, hl⟩ := checkPathN_sound hadj_snd hp6
              set u0 : Fin 10 := ⟨pw &&& 15, hu0⟩
              set uEnd : Fin 10 := L[6]'(by omega)
              have hu0_S : u0 ∈ S := (maskOfSet_testBit_fin S u0).mp hb0
              have huEnd_S : uEnd ∈ S := (maskOfSet_testBit_fin S uEnd).mp (by simpa [uEnd, hl] using hbEnd)
              have hne_fin : u0 ≠ uEnd := by
                intro h; apply hne
                have := congrArg Fin.val h; dsimp [u0, uEnd] at this; rw [hl] at this; exact this
              exact ⟨fun _ => ⟨u0, hu0_S, uEnd, huEnd_S, hne_fin, ⟨L, hP, hlen, h0, rfl⟩⟩,
                     fun hnp => False.elim (hnp ((isPure_maskOfSet S).mp hpure))⟩
            · rw [if_neg (by simp [hk3])] at hok
              by_cases hk4 : kd = 4
              · rw [if_pos (beq_iff_eq.mpr hk4)] at hok
                have hnp : ¬ IsPureMask S := by
                  intro hp; rw [← isPure_maskOfSet] at hp; simp [hp] at hok
                exact ⟨fun hp => False.elim (hnp hp), fun _ => by simp [collectMix2, hk4]⟩
              · rw [if_neg (by simp [hk4])] at hok; cases hok
        · obtain ⟨h1, h2⟩ := ih trest hchk.2 htail
          exact ⟨h1, fun hnp => by
            simp only [collectMix2]; split_ifs
            · exact List.mem_cons_of_mem _ (h2 hnp)
            · exact h2 hnp⟩
  obtain ⟨zi, hzi, hzeq⟩ := s3_2_find hadm.1 hc2
  have hlen2 : s3_2.length = 35 := by
    have hv := s3Lists_valid
    simp only [s3ListsValidBool, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.1.1.1.1.1.1.1.1.2
  have hmem : maskOfSet S ∈ s3_2 := by
    rw [← hzeq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem (by omega)
  exact hgen s3_2 st2 hst2 hmem

/-! ## 3. Exact Arithmetic Helpers for Cert C (`ie` and `full`) -/

lemma ie_foldl_eq {H1 : SimpleGraph (Fin 10)} [DecidableRel H1.Adj]
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1)) (S : Finset (Fin 10)) :
    (List.range 10).foldl (fun acc u =>
      if (maskOfSet S).testBit u then
        acc + (List.range 10).foldl (fun a2 v =>
          if (maskOfSet S).testBit v && (adjNat (maskOf10 H1)).testBit (10 * u + v) then a2 + 1 else a2) 0
      else acc) 0 =
    ((S ×ˢ S).filter (fun p => H1.Adj p.1 p.2)).card := by
  have hinner : ∀ u : Fin 10,
      (List.range 10).foldl (fun a2 v =>
        if (maskOfSet S).testBit v && (adjNat (maskOf10 H1)).testBit (10 * u.val + v) then a2 + 1 else a2) 0 =
      (S.filter (fun v => H1.Adj u v)).card := by
    intro u
    rw [foldl_add_boole_range]
    refine Finset.card_bij (fun v hv => ⟨v, Finset.mem_range.mp (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv
      have h := (Finset.mem_filter.mp hv).2
      simp only [Bool.and_eq_true] at h
      exact Finset.mem_filter.mpr ⟨(maskOfSet_testBit_fin S ⟨v, _⟩).mp h.1,
        (adjNat_testBit_iff hcyc1 hno9_1 u ⟨v, _⟩).mp h.2⟩
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro v hv
      obtain ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
      exact ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, by
        simp [(maskOfSet_testBit_fin S v).mpr hvS, (adjNat_testBit_iff hcyc1 hno9_1 u v).mpr hadj]⟩, Fin.ext rfl⟩
  have hfold_sum : ∀ (n : ℕ) (f : ℕ → ℕ),
      (List.range n).foldl (fun acc u => acc + f u) 0 = ∑ u ∈ Finset.range n, f u := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
  have hrew : (List.range 10).foldl (fun acc u =>
      if (maskOfSet S).testBit u then
        acc + (List.range 10).foldl (fun a2 v =>
          if (maskOfSet S).testBit v && (adjNat (maskOf10 H1)).testBit (10 * u + v) then a2 + 1 else a2) 0
      else acc) 0 =
      (List.range 10).foldl (fun acc u =>
        acc + (if (maskOfSet S).testBit u then
          (List.range 10).foldl (fun a2 v =>
            if (maskOfSet S).testBit v && (adjNat (maskOf10 H1)).testBit (10 * u + v) then a2 + 1 else a2) 0
        else 0)) 0 := by
    congr 1; funext acc u; split_ifs <;> omega
  rw [hrew, hfold_sum]
  have hsum_fin : ∑ u ∈ Finset.range 10,
      (if (maskOfSet S).testBit u then
        (List.range 10).foldl (fun a2 v =>
          if (maskOfSet S).testBit v && (adjNat (maskOf10 H1)).testBit (10 * u + v) then a2 + 1 else a2) 0
      else 0) = ∑ u ∈ S, (S.filter (fun v => H1.Adj u v)).card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u hu => ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_ ?_
    · intro u hu; exact (maskOfSet_testBit_fin S ⟨u, _⟩).mp (Finset.mem_filter.mp hu).2
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro u hu; exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, (maskOfSet_testBit_fin S u).mpr hu⟩, Fin.ext rfl⟩
    · intro u hu; exact hinner ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩
  rw [hsum_fin]
  have hcard_prod : ((S ×ˢ S).filter (fun p => H1.Adj p.1 p.2)).card =
      ∑ u ∈ S, (S.filter (fun v => H1.Adj u v)).card := by
    -- Use `Finset.card_biUnion` over `u ∈ S` of `(S.filter (H1.Adj u)).image (u, ·)`!
    have heq : (S ×ˢ S).filter (fun p => H1.Adj p.1 p.2) =
        S.biUnion (fun u => (S.filter (fun v => H1.Adj u v)).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp [and_assoc]
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro u _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  exact hcard_prod.symm

lemma full_foldl_eq {H1 : SimpleGraph (Fin 10)} [DecidableRel H1.Adj]
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1)) (S : Finset (Fin 10)) :
    (List.range 10).foldl (fun acc v =>
      if !((maskOfSet S).testBit v) &&
         (List.range 10).all (fun u => !((maskOfSet S).testBit u) || (adjNat (maskOf10 H1)).testBit (10 * v + u))
      then acc + 1 else acc) 0 =
    (Finset.univ.filter (fun v : Fin 10 => v ∉ S ∧ ∀ u ∈ S, H1.Adj v u)).card := by
  rw [foldl_add_boole_range]
  refine Finset.card_bij (fun v hv => ⟨v, Finset.mem_range.mp (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
  · intro v hv
    have hv10 : v < 10 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have h := (Finset.mem_filter.mp hv).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hmem; exact Bool.false_ne_true (h.1.symm.trans ((maskOfSet_testBit_fin S ⟨v, hv10⟩).mpr hmem))
    · intro u hu
      rcases h.2 u.val u.isLt with hnu | hadj
      · exact False.elim (Bool.false_ne_true (hnu.symm.trans ((maskOfSet_testBit_fin S u).mpr hu)))
      · exact (adjNat_testBit_iff hcyc1 hno9_1 ⟨v, hv10⟩ u).mp hadj
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro v hv
    obtain ⟨_, hnot, hall⟩ := Finset.mem_filter.mp hv
    refine ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, ?_⟩, Fin.ext rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · cases hb : (maskOfSet S).testBit v.val
      · rfl
      · exact False.elim (hnot ((maskOfSet_testBit_fin S v).mp hb))
    · intro u hu
      cases hb : (maskOfSet S).testBit u
      · exact Or.inl rfl
      · exact Or.inr ((adjNat_testBit_iff hcyc1 hno9_1 v ⟨u, hu⟩).mpr (hall ⟨u, hu⟩ ((maskOfSet_testBit_fin S ⟨u, hu⟩).mp hb)))

/-! ## 4. Extracting `ExceptionalCertsAE H1` from `exc_verified_of_lt` -/

set_option maxHeartbeats 800000 in
theorem certAE_of_exc {H1 : SimpleGraph (Fin 10)} [DecidableRel H1.Adj]
    (hcyc1 : ∀ i : Fin 10, H1.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9_1 : ¬ (cycleGraph 9 ⊑ H1))
    {idx : ℕ} (hidx : idx < 538) (hmask1 : maskOf10 H1 = lookupExc idx) :
    ExceptionalCertsAE H1 := by
  obtain ⟨row, st4, st3, incomp, I0, I1, st2, hexc⟩ := exc_verified_of_lt idx hidx
  unfold checkExcOne at hexc
  simp only [Bool.and_eq_true] at hexc
  have hcertA  := hexc.1.1.1.1.1.1.2
  have hst4Ok  := hexc.1.1.1.1.1.2
  have hst3Ok  := hexc.1.1.1.1.2
  have hincOk  := hexc.1.1.1.2
  have hcertBC := hexc.1.1.2
  have hcertD  := hexc.1.2
  have hcertE  := hexc.2
  rw [← hmask1] at hcertA hst4Ok hst3Ok hincOk hcertBC hcertD hcertE
  set adj := adjNat (maskOf10 H1)
  set incompBits := buildIncompBits incomp 0
  set adm4 := collectAdmIdx 0 s3_4 st4
  set adm3 := collectAdmIdx 0 s3_3 st3
  have hk_eq : 10 + popc25 (maskOf10 H1) = H1.edgeFinset.card := (edgeFinset_card_eq_10 hcyc1 hno9_1).symm
  -- Helper: any admissible 4-mask `S` lies in `adm4`!
  have hadm4_mem : ∀ S : Finset (Fin 10), IsAdmissibleMask H1 S → S.card = 4 →
      ∃ si < 25, (si, maskOfSet S) ∈ adm4 ∧ lookupS34_3 si = maskOfSet S := by
    intro S hadm hc4
    obtain ⟨si, hsi, hget, hlook⟩ := s3_4_find hadm.1 hc4
    have hlen4 : s3_4.length = 25 := by
      have hv := s3Lists_valid; simp only [s3ListsValidBool, Bool.and_eq_true, beq_iff_eq] at hv
      exact hv.1.1.1.1.1.1.1.1.1.1.1.1
    have hno : ∀ kd vo pw, checkMaskWit adj s3_4[si]! 4 kd vo pw = false := by
      intro kd vo pw; rw [hget, ← hc4]
      cases h : checkMaskWit adj (maskOfSet S) S.card kd vo pw
      · rfl
      · exact False.elim (checkMaskWit_sound hcyc1 hno9_1 h hadm)
    have hmem := checkStList_collectAdm 0 s3_4 st4 hst4Ok si (hlen4 ▸ hsi) hno
    rw [Nat.zero_add, hget] at hmem
    exact ⟨si, hsi, hmem, hlook⟩
  -- Helper: any admissible 3-mask `T` lies in `adm3`!
  have hadm3_mem : ∀ T : Finset (Fin 10), IsAdmissibleMask H1 T → T.card = 3 →
      ∃ ti < 50, (ti, maskOfSet T) ∈ adm3 ∧ lookupS34_3 (25 + ti) = maskOfSet T ∧ lookupS33 ti = maskOfSet T := by
    intro T hadm hc3
    obtain ⟨ti, hti, hget, hlook1, hlook2⟩ := s3_3_find hadm.1 hc3
    have hlen3 : s3_3.length = 50 := by
      have hv := s3Lists_valid; simp only [s3ListsValidBool, Bool.and_eq_true, beq_iff_eq] at hv
      exact hv.1.1.1.1.1.1.1.1.1.1.1.2
    have hno : ∀ kd vo pw, checkMaskWit adj s3_3[ti]! 3 kd vo pw = false := by
      intro kd vo pw; rw [hget, ← hc3]
      cases h : checkMaskWit adj (maskOfSet T) T.card kd vo pw
      · rfl
      · exact False.elim (checkMaskWit_sound hcyc1 hno9_1 h hadm)
    have hmem := checkStList_collectAdm 0 s3_3 st3 hst3Ok ti (hlen3 ▸ hti) hno
    rw [Nat.zero_add, hget] at hmem
    exact ⟨ti, hti, hmem, hlook1, hlook2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cert A
    rw [← hk_eq]; exact decide_eq_true_eq.mp hcertA
  · -- Cert B
    intro S hadmS hS4 hnpS T hadmT hT3 hcompat
    obtain ⟨si, hsi, hS_mem, hSlook⟩ := hadm4_mem S hadmS hS4
    obtain ⟨ti, hti, hT_mem, _, hTlook⟩ := hadm3_mem T hadmT hT3
    have hBC_S := (List.all_eq_true.mp hcertBC) (si, maskOfSet S) hS_mem
    have hnp_b : isPure (maskOfSet S) = false := by
      cases hp : isPure (maskOfSet S)
      · rfl
      · exact False.elim (hnpS ((isPure_maskOfSet S).mp hp))
    simp only [hnp_b, Bool.not_false, ↓reduceIte] at hBC_S
    have hbit0 := incompBits_false_of_compat hcyc1 hno9_1 hincOk (by omega : si < 75) hti hSlook hTlook hcompat
    have hT_in_c : (ti, maskOfSet T) ∈ adm3.filter (fun p => !(incompBits.testBit (50 * si + p.1))) :=
      List.mem_filter.mpr ⟨hT_mem, by simp [incompBits, hbit0]⟩
    have hemp : (adm3.filter (fun p => !(incompBits.testBit (50 * si + p.1)))) = [] := List.isEmpty_iff.mp hBC_S
    rw [hemp] at hT_in_c; cases hT_in_c
  · -- Cert C
    intro S hadmS hS4 hpS
    obtain ⟨si, hsi, hS_mem, hSlook⟩ := hadm4_mem S hadmS hS4
    have hBC_S := (List.all_eq_true.mp hcertBC) (si, maskOfSet S) hS_mem
    have hp_b : isPure (maskOfSet S) = true := (isPure_maskOfSet S).mpr hpS
    rw [if_neg (by simp [hp_b])] at hBC_S
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hBC_S
    obtain ⟨⟨⟨⟨hlen1, hcomp_same⟩, hind_opp⟩, hie⟩, hfull⟩ := hBC_S
    rw [beq_iff_eq] at hlen1 hie
    rw [decide_eq_true_eq] at hfull
    have hp0_iff : ((maskOfSet S &&& P0) == maskOfSet S) = true ↔ S ⊆ EvenPart := by
      rw [beq_iff_eq, maskOfSet_and_P0]
    have hpSame_eq : (if ((maskOfSet S &&& P0) == maskOfSet S) = true then P0 else P1) =
        (if S ⊆ EvenPart then P0 else P1) := by
      by_cases h : S ⊆ EvenPart
      · rw [if_pos (hp0_iff.mpr h), if_pos h]
      · rw [if_neg (fun hx => h (hp0_iff.mp hx)), if_neg h]
    have hpOpp_eq : (if (if ((maskOfSet S &&& P0) == maskOfSet S) = true then P0 else P1) = P0 then P1 else P0) =
        (if S ⊆ EvenPart then P1 else P0) := by
      rw [hpSame_eq]; by_cases h : S ⊆ EvenPart <;> simp [h, P0, P1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Unique admissible 4-mask
      intro S' hadmS' hS'4
      obtain ⟨si', _, hS'_mem, _⟩ := hadm4_mem S' hadmS' hS'4
      rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
      rw [hx, List.mem_singleton] at hS_mem hS'_mem
      have hmeq : maskOfSet S' = maskOfSet S := congrArg Prod.snd (hS'_mem.trans hS_mem.symm)
      rw [← setOfMask_maskOfSet S', ← setOfMask_maskOfSet S, hmeq]
    · -- Compatible 3-masks lie in P_same
      intro T hadmT hT3 hcompat
      obtain ⟨ti, hti, hT_mem, _, hTlook⟩ := hadm3_mem T hadmT hT3
      have hbit0 := incompBits_false_of_compat hcyc1 hno9_1 hincOk (by omega : si < 75) hti hSlook hTlook hcompat
      have hT_in_c : (ti, maskOfSet T) ∈ adm3.filter (fun p => !(incompBits.testBit (50 * si + p.1))) :=
        List.mem_filter.mpr ⟨hT_mem, by simp [incompBits, hbit0]⟩
      have hTsame := beq_iff_eq.mp ((List.all_eq_true.mp hcomp_same) (ti, maskOfSet T) hT_in_c)
      dsimp only at hTsame
      rw [hpSame_eq] at hTsame
      by_cases h : S ⊆ EvenPart
      · simp only [h, ↓reduceIte] at hTsame ⊢; exact (maskOfSet_and_P0 T).mp hTsame
      · simp only [h, ↓reduceIte] at hTsame ⊢; exact (maskOfSet_and_P1 T).mp hTsame
    · -- P_opp independent
      dsimp only at hind_opp
      rw [show (if ((if (maskOfSet S &&& P0 == maskOfSet S) = true then P0 else P1) == P0) = true then P1 else P0) =
          (if (if (maskOfSet S &&& P0 == maskOfSet S) = true then P0 else P1) = P0 then P1 else P0) by
        simp [beq_iff_eq]] at hind_opp
      rw [hpOpp_eq] at hind_opp
      have hind := isIndepOn_sound hcyc1 hno9_1 hind_opp
      by_cases h : S ⊆ EvenPart
      · simp only [h, ↓reduceIte] at hind ⊢; rwa [setOfMask_P1] at hind
      · simp only [h, ↓reduceIte] at hind ⊢; rwa [setOfMask_P0] at hind
    · -- Exactly 1 internal edge (`ordered = 2`)
      dsimp only [adj] at hie
      rw [← ie_foldl_eq hcyc1 hno9_1 S]; simpa only [Bool.and_eq_true] using hie
    · -- At least 3 full neighbors outside `S`
      dsimp only [adj] at hfull
      rw [← full_foldl_eq hcyc1 hno9_1 S]; simpa only [Bool.and_eq_true] using hfull
  · -- Cert D1
    intro hk16 S hadmS hS3 hnpS T hadmT hT3 hcompat
    obtain ⟨si, hsi, hS_mem, hSlook, _⟩ := hadm3_mem S hadmS hS3
    obtain ⟨ti, hti, hT_mem, _, hTlook⟩ := hadm3_mem T hadmT hT3
    have hD_S := (List.all_eq_true.mp hcertD) (si, maskOfSet S) hS_mem
    have hnp_b : isPure (maskOfSet S) = false := by
      cases hp : isPure (maskOfSet S)
      · rfl
      · exact False.elim (hnpS ((isPure_maskOfSet S).mp hp))
    simp only [hnp_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hD_S
    rcases hD_S.1 with hlt16 | hemp
    · omega
    · have hbit0 := incompBits_false_of_compat hcyc1 hno9_1 hincOk (by omega : 25 + si < 75) hti hSlook hTlook hcompat
      have hT_in_c : (ti, maskOfSet T) ∈ adm3.filter (fun p => !(incompBits.testBit (50 * (25 + si) + p.1))) :=
        List.mem_filter.mpr ⟨hT_mem, by simp [incompBits, hbit0]⟩
      rw [List.isEmpty_iff.mp hemp] at hT_in_c; cases hT_in_c
  · -- Cert D2
    intro S hadmS hS3 hnpS ⟨T0, hadmT0, hT03, hpT0, hcompat0⟩ X Y hX hY
    obtain ⟨si, hsi, hS_mem, hSlook, _⟩ := hadm3_mem S hadmS hS3
    obtain ⟨t0, ht0, hT0_mem, _, hT0look⟩ := hadm3_mem T0 hadmT0 hT03
    have hD_S := (List.all_eq_true.mp hcertD) (si, maskOfSet S) hS_mem
    have hnp_b : isPure (maskOfSet S) = false := by
      cases hp : isPure (maskOfSet S)
      · rfl
      · exact False.elim (hnpS ((isPure_maskOfSet S).mp hp))
    simp only [hnp_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hD_S
    set compat3 := adm3.filter (fun p => !(incompBits.testBit (50 * (25 + si) + p.1)))
    have hbit0 := incompBits_false_of_compat hcyc1 hno9_1 hincOk (by omega : 25 + si < 75) ht0 hSlook hT0look hcompat0
    have hT0_c : (t0, maskOfSet T0) ∈ compat3 := List.mem_filter.mpr ⟨hT0_mem, by simp [incompBits, hbit0]⟩
    have hany_pure : compat3.any (fun p => isPure p.2) = true :=
      List.any_eq_true.mpr ⟨(t0, maskOfSet T0), hT0_c, (isPure_maskOfSet T0).mpr hpT0⟩
    have hall_u : (maskOfSet S :: compat3.map Prod.snd).all (fun x =>
        (maskOfSet S :: compat3.map Prod.snd).all (fun y =>
          (List.range 10).any (fun i => x.testBit i && (y.testBit ((i + 2) % 10) || y.testBit ((i + 8) % 10))))) = true := by
      rcases hD_S.2 with hnot | hok
      · rw [hany_pure] at hnot; simp at hnot
      · exact hok
    have hmem_u : ∀ Z : Finset (Fin 10),
        (Z = S ∨ (IsAdmissibleMask H1 Z ∧ Z.card = 3 ∧ IsCompatible H1 S Z)) →
        maskOfSet Z ∈ maskOfSet S :: compat3.map Prod.snd := by
      rintro Z (rfl | ⟨hadmZ, hZ3, hcompatZ⟩)
      · exact List.mem_cons_self
      · obtain ⟨tz, htz, hZ_mem, _, hZlook⟩ := hadm3_mem Z hadmZ hZ3
        have hbZ := incompBits_false_of_compat hcyc1 hno9_1 hincOk (by omega : 25 + si < 75) htz hSlook hZlook hcompatZ
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(tz, maskOfSet Z), List.mem_filter.mpr ⟨hZ_mem, by simp [incompBits, hbZ]⟩, rfl⟩)
    have hXY := (List.all_eq_true.mp ((List.all_eq_true.mp hall_u) (maskOfSet X) (hmem_u X hX))) (maskOfSet Y) (hmem_u Y hY)
    rw [List.any_eq_true] at hXY
    obtain ⟨i, hi_mem, hi_ok⟩ := hXY
    have hi10 : i < 10 := List.mem_range.mp hi_mem
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hi_ok
    refine ⟨⟨i, hi10⟩, (maskOfSet_testBit_fin X ⟨i, hi10⟩).mp hi_ok.1, ?_⟩
    rcases hi_ok.2 with h2 | h8
    · left; exact (maskOfSet_testBit_fin Y ⟨(i + 2) % 10, Nat.mod_lt _ (by omega)⟩).mp h2
    · right; exact (maskOfSet_testBit_fin Y ⟨(i + 8) % 10, Nat.mod_lt _ (by omega)⟩).mp h8
  · -- Cert E1
    rintro ⟨L, hadmL, hL3, hLeven⟩ ⟨M, hadmM, hM3, hModd⟩
    obtain ⟨tL, _, hL_mem, _, _⟩ := hadm3_mem L hadmL hL3
    obtain ⟨tM, _, hM_mem, _, _⟩ := hadm3_mem M hadmM hM3
    have hhasL : adm3.any (fun p => (p.2 &&& P0) == p.2) = true :=
      List.any_eq_true.mpr ⟨(tL, maskOfSet L), hL_mem, beq_iff_eq.mpr ((maskOfSet_and_P0 L).mpr hLeven)⟩
    have hhasM : adm3.any (fun p => (p.2 &&& P1) == p.2) = true :=
      List.any_eq_true.mpr ⟨(tM, maskOfSet M), hM_mem, beq_iff_eq.mpr ((maskOfSet_and_P1 M).mpr hModd)⟩
    simp only [hhasL, hhasM, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcertE
    obtain ⟨⟨⟨⟨⟨hI0P, hI1P⟩, hI0ind⟩, hI1ind⟩, hsum8⟩, _⟩ := hcertE
    refine ⟨setOfMask I0, setOfMask I1, setOfMask_sub_EvenPart hI0P, setOfMask_sub_OddPart hI1P,
      isIndepOn_sound hcyc1 hno9_1 hI0ind, isIndepOn_sound hcyc1 hno9_1 hI1ind, ?_⟩
    rwa [← popc10_eq_card I0, ← popc10_eq_card I1]
  · -- Cert E2
    rintro ⟨L, hadmL, hL3, hLeven⟩ ⟨M, hadmM, hM3, hModd⟩ hk17
    obtain ⟨tL, _, hL_mem, _, _⟩ := hadm3_mem L hadmL hL3
    obtain ⟨tM, _, hM_mem, _, _⟩ := hadm3_mem M hadmM hM3
    have hhasL : adm3.any (fun p => (p.2 &&& P0) == p.2) = true :=
      List.any_eq_true.mpr ⟨(tL, maskOfSet L), hL_mem, beq_iff_eq.mpr ((maskOfSet_and_P0 L).mpr hLeven)⟩
    have hhasM : adm3.any (fun p => (p.2 &&& P1) == p.2) = true :=
      List.any_eq_true.mpr ⟨(tM, maskOfSet M), hM_mem, beq_iff_eq.mpr ((maskOfSet_and_P1 M).mpr hModd)⟩
    simp only [hhasL, hhasM, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hcertE
    have hge17 : ¬ (10 + popc25 (maskOf10 H1) < 17) := by omega
    have hE17 := hcertE.2.resolve_left hge17
    have hst2Ok : checkSt2List adj s3_2 st2 = true := hE17.1
    have hmixOk := hE17.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hadmS hS2 hpS
      exact (checkSt2List_sound hcyc1 hno9_1 hst2Ok hadmS hS2).1 hpS
    · intro hk18 S hadmS hS2
      by_contra hnp
      have hmS := (checkSt2List_sound hcyc1 hno9_1 hst2Ok hadmS hS2).2 hnp
      cases hcol : collectMix2 s3_2 st2 with
      | nil => rw [hcol] at hmS; cases hmS
      | cons sm rest =>
        cases rest with
        | nil =>
          rw [hcol] at hmixOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hmixOk
          omega
        | cons _ _ => rw [hcol] at hmixOk; cases hmixOk
    · intro S1 S2 hadm1 h12 hnp1 hadm2 h22 hnp2
      have hm1 := (checkSt2List_sound hcyc1 hno9_1 hst2Ok hadm1 h12).2 hnp1
      have hm2 := (checkSt2List_sound hcyc1 hno9_1 hst2Ok hadm2 h22).2 hnp2
      cases hcol : collectMix2 s3_2 st2 with
      | nil => rw [hcol] at hm1; cases hm1
      | cons sm rest =>
        cases rest with
        | nil =>
          rw [hcol, List.mem_singleton] at hm1 hm2
          rw [← setOfMask_maskOfSet S1, ← setOfMask_maskOfSet S2, hm1, hm2]
        | cons _ _ => rw [hcol] at hmixOk; cases hmixOk
    · intro S hadmS hS2 hnpS
      have hmS := (checkSt2List_sound hcyc1 hno9_1 hst2Ok hadmS hS2).2 hnpS
      cases hcol : collectMix2 s3_2 st2 with
      | nil => rw [hcol] at hmS; cases hmS
      | cons sm rest =>
        cases rest with
        | nil =>
          rw [hcol] at hmixOk hmS
          rw [List.mem_singleton] at hmS
          simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hmixOk
          obtain ⟨_, i, hi5, hsm_eq⟩ := hmixOk
          refine ⟨⟨i, hi5⟩, ?_⟩
          ext u
          rw [← maskOfSet_testBit_fin, hmS, hsm_eq, Nat.testBit_or, Bool.or_eq_true,
              Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
              Bool.and_eq_true, Bool.and_eq_true,
              Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.testBit_one_eq_true_iff_self_eq_zero,
              decide_eq_true_eq, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact Fin.ext (by dsimp; omega)
            · right; exact Fin.ext (by dsimp; omega)
          · rintro (rfl | rfl)
            · left; dsimp; omega
            · right; dsimp; omega
        | cons _ _ => rw [hcol] at hmixOk; cases hmixOk

/-! ## 5. Transporting `ExceptionalCertsAE` Along Dihedral Isomorphism & Final Theorem -/

lemma hasPath8Omitting_of_iso {G H : SimpleGraph (Fin 10)} (iso : G ≃g H) {u v vOm : Fin 10}
    (hp : HasPath8Omitting G u v vOm) : HasPath8Omitting H (iso u) (iso v) (iso vOm) := by
  obtain ⟨L, ⟨hnd, hch⟩, hlen, hno, h0, h8⟩ := hp
  refine ⟨L.map iso, ⟨hnd.map iso.injective, ?_⟩, by simp [hlen], ?_, by simp [h0], by simp [h8]⟩
  · rw [isChain_iff_getElem]; intro i hi
    simp only [List.length_map] at hi; simp only [List.getElem_map]
    exact iso.map_rel_iff.mpr ((isChain_iff_getElem L).mp hch i hi)
  · intro w hw hEq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hno x hx (iso.injective hEq)

lemma isCompatible_of_iso {H : SimpleGraph (Fin 10)} (e : Equiv.Perm (Fin 10)) (S T : Finset (Fin 10)) :
    IsCompatible (H.comap e.symm) (S.image e) (T.image e) ↔ IsCompatible H S T := by
  -- Build explicit graph isomorphism `adjoinTwo (H.comap e.symm) (S.image e) (T.image e) ≃g adjoinTwo H S T`!
  let f : Fin 12 → Fin 12 := fun a =>
    if ha : a.val < 10 then ⟨(e.symm ⟨a.val, ha⟩).val, by omega⟩ else a
  let g : Fin 12 → Fin 12 := fun a =>
    if ha : a.val < 10 then ⟨(e ⟨a.val, ha⟩).val, by omega⟩ else a
  have hfg : Function.LeftInverse g f := by
    intro a; ext; by_cases ha : a.val < 10
    · simp only [f, g, ha, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
    · simp [f, g, ha]
  have hgf : Function.RightInverse g f := by
    intro a; ext; by_cases ha : a.val < 10
    · simp only [f, g, ha, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
    · simp [f, g, ha]
  let iso : adjoinTwo (H.comap e.symm) (S.image e) (T.image e) ≃g adjoinTwo H S T := {
    toEquiv := ⟨f, g, hfg, hgf⟩
    map_rel_iff' := by
      intro a b
      dsimp only [Equiv.coe_fn_mk]
      unfold adjoinTwo
      dsimp only
      by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
      · simp only [f, ha, hb, ↓reduceDIte, Fin.is_lt, Fin.eta, SimpleGraph.comap_adj]
      · simp only [f, ha, hb, ↓reduceDIte, Fin.is_lt, Fin.eta]
        have hmem_e : ∀ (U : Finset (Fin 10)), e.symm ⟨a.val, ha⟩ ∈ U ↔ ⟨a.val, ha⟩ ∈ U.image e := by
          intro U; constructor
          · intro h; exact Finset.mem_image.mpr ⟨_, h, e.apply_symm_apply _⟩
          · intro h; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
            rw [← hxe, e.symm_apply_apply]; exact hx
        by_cases hb10 : b.val = 10 <;> simp [hb10, hmem_e]
      · simp only [f, ha, hb, ↓reduceDIte, Fin.is_lt, Fin.eta]
        have hmem_e : ∀ (U : Finset (Fin 10)), e.symm ⟨b.val, hb⟩ ∈ U ↔ ⟨b.val, hb⟩ ∈ U.image e := by
          intro U; constructor
          · intro h; exact Finset.mem_image.mpr ⟨_, h, e.apply_symm_apply _⟩
          · intro h; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
            rw [← hxe, e.symm_apply_apply]; exact hx
        by_cases ha10 : a.val = 10 <;> simp [ha10, hmem_e]
      · simp [f, ha, hb]
  }
  unfold IsCompatible
  exact not_congr (isContained_of_iso iso)

lemma degree_comap_perm {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (e : Equiv.Perm (Fin 10)) (v : Fin 10) :
    (H.comap e.symm).degree (e v) = H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    change H.Adj (e.symm (e v)) (e.symm w) at hw; simpa using hw
  · intro _ _ _ _ h; exact e.symm.injective h
  · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    rw [SimpleGraph.mem_neighborFinset]; change H.Adj (e.symm (e v)) (e.symm (e u)); simpa using hu

lemma isAdmissibleMask_of_dihedral {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    {e : Equiv.Perm (Fin 10)} (he : IsDihedralPerm e) (S : Finset (Fin 10)) :
    IsAdmissibleMask (H.comap e.symm) (S.image e) ↔ IsAdmissibleMask H S := by
  let iso : H.comap e.symm ≃g H := pushGraphIso H e
  have hs3 : IsStep3Free (S.image e) ↔ IsStep3Free S := by
    unfold IsStep3Free
    have hsym : ∀ (U : Finset (Fin 10)),
        (∀ u ∈ U, ∀ v ∈ U, (u.val + 10 - v.val) % 10 ≠ 3) ↔
        (∀ u ∈ U, ∀ v ∈ U, ¬ ((u.val + 10 - v.val) % 10 = 3 ∨ (v.val + 10 - u.val) % 10 = 3)) := by
      intro U; constructor
      · intro h u hu v hv hor; rcases hor with h1 | h2
        · exact h u hu v hv h1
        · exact h v hv u hu h2
      · intro h u hu v hv h1; exact h u hu v hv (Or.inl h1)
    rw [hsym, hsym]
    constructor
    · intro h u hu v hv hor
      exact h (e u) (Finset.mem_image_of_mem e hu) (e v) (Finset.mem_image_of_mem e hv) ((he.2.1 u v).mpr hor)
    · intro h u hu v hv hor
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
      exact h u0 hu0 v0 hv0 ((he.2.1 u0 v0).mp hor)
  have hiso_apply : ∀ x : Fin 10, iso x = e.symm x := fun _ => rfl
  have hiso_symm_apply : ∀ x : Fin 10, iso.symm x = e x := fun _ => rfl
  have hmem_img : ∀ x : Fin 10, e x ∈ S.image e ↔ x ∈ S := fun x =>
    ⟨fun h => by obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h; rwa [← e.injective hye], Finset.mem_image_of_mem e⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hs3.mp h1, ?_, ?_⟩
    · intro u hu v hv hne hp
      have hp' := hasSimplePathOfLen_of_iso iso.symm hp
      rw [hiso_symm_apply, hiso_symm_apply] at hp'
      exact h2 (e u) (Finset.mem_image_of_mem e hu) (e v) (Finset.mem_image_of_mem e hv)
        (fun h => hne (e.injective h)) hp'
    · intro vOm hdeg u hu v hv hne hp
      have hdeg' : (H.comap e.symm).degree (e vOm) < (S.image e).card - (if e vOm ∈ S.image e then 1 else 0) := by
        rw [degree_comap_perm, Finset.card_image_of_injective _ e.injective]
        simpa [hmem_img vOm] using hdeg
      have hp' := hasPath8Omitting_of_iso iso.symm hp
      rw [hiso_symm_apply, hiso_symm_apply, hiso_symm_apply] at hp'
      exact h3 (e vOm) hdeg' (e u) (Finset.mem_image_of_mem e hu) (e v) (Finset.mem_image_of_mem e hv)
        (fun h => hne (e.injective h)) hp'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hs3.mpr h1, ?_, ?_⟩
    · intro u hu v hv hne hp
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
      have hp' := hasSimplePathOfLen_of_iso iso hp
      rw [hiso_apply, hiso_apply, e.symm_apply_apply, e.symm_apply_apply] at hp'
      exact h2 u0 hu0 v0 hv0 (fun h => hne (congrArg e h)) hp'
    · intro vOm hdeg u hu v hv hne hp
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
      set w0 := e.symm vOm
      have hvOm : vOm = e w0 := (e.apply_symm_apply vOm).symm
      rw [hvOm] at hdeg hp
      have hdeg' : H.degree w0 < S.card - (if w0 ∈ S then 1 else 0) := by
        rw [degree_comap_perm, Finset.card_image_of_injective _ e.injective] at hdeg
        simpa [hmem_img w0] using hdeg
      have hp' := hasPath8Omitting_of_iso iso hp
      rw [hiso_apply, hiso_apply, hiso_apply, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] at hp'
      exact h3 w0 hdeg' u0 hu0 v0 hv0 (fun h => hne (congrArg e h)) hp'

lemma dihedral_parity_dichotomy {e : Equiv.Perm (Fin 10)} (he : IsDihedralPerm e) :
    (∀ u : Fin 10, (e u).val % 2 = u.val % 2) ∨ (∀ u : Fin 10, (e u).val % 2 ≠ u.val % 2) := by
  by_cases h0 : (e 0).val % 2 = 0
  · left; intro u
    have h := he.1 u 0
    simp only [Fin.val_zero, Nat.zero_mod, h0] at h
    omega
  · right; intro u
    have h := he.1 u 0
    have h01 : (e 0).val % 2 = 1 := by omega
    simp only [Fin.val_zero, Nat.zero_mod, h01] at h
    omega

lemma exceptionalCertsAE_of_dihedral {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    {e : Equiv.Perm (Fin 10)} (he : IsDihedralPerm e)
    (hc : ExceptionalCertsAE (H.comap e.symm)) :
    ExceptionalCertsAE H := by
  have hcard_eq : H.edgeFinset.card = (H.comap e.symm).edgeFinset.card :=
    (edgeFinset_card_of_iso (pushGraphIso H e)).symm
  -- Determine whether `e` fixes `(EvenPart, OddPart)` or swaps them
  have hparts : (EvenPart.image e = EvenPart ∧ OddPart.image e = OddPart) ∨
      (EvenPart.image e = OddPart ∧ OddPart.image e = EvenPart) := by
    rcases dihedral_parity_dichotomy he with hfix | hswap
    · left; constructor <;> (ext x; simp only [Finset.mem_image, EvenPart, OddPart, Finset.mem_filter, Finset.mem_univ, true_and]; constructor)
      · rintro ⟨u, hu, rfl⟩; rw [hfix u, hu]
      · intro hx; exact ⟨e.symm x, by have := hfix (e.symm x); simp at this; omega, e.apply_symm_apply x⟩
      · rintro ⟨u, hu, rfl⟩; rw [hfix u, hu]
      · intro hx; exact ⟨e.symm x, by have := hfix (e.symm x); simp at this; omega, e.apply_symm_apply x⟩
    · right; constructor <;> (ext x; simp only [Finset.mem_image, EvenPart, OddPart, Finset.mem_filter, Finset.mem_univ, true_and]; constructor)
      · rintro ⟨u, hu, rfl⟩; have := hswap u; omega
      · intro hx; exact ⟨e.symm x, by have := hswap (e.symm x); simp at this; omega, e.apply_symm_apply x⟩
      · rintro ⟨u, hu, rfl⟩; have := hswap u; omega
      · intro hx; exact ⟨e.symm x, by have := hswap (e.symm x); simp at this; omega, e.apply_symm_apply x⟩
  have hsub_img : ∀ (S P : Finset (Fin 10)), S.image e ⊆ P.image e ↔ S ⊆ P := by
    intro S P; constructor
    · intro h x hx
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem e hx))
      rwa [e.injective hye] at hy
    · intro h; exact Finset.image_subset_image h
  have hpure_iff : ∀ S : Finset (Fin 10), IsPureMask (S.image e) ↔ IsPureMask S := by
    intro S; unfold IsPureMask
    rcases hparts with ⟨he1, ho1⟩ | ⟨he1, ho1⟩
    · have h1 : S.image e ⊆ EvenPart ↔ S ⊆ EvenPart := by
        calc S.image e ⊆ EvenPart ↔ S.image e ⊆ EvenPart.image e := by rw [he1]
          _ ↔ S ⊆ EvenPart := hsub_img S EvenPart
      have h2 : S.image e ⊆ OddPart ↔ S ⊆ OddPart := by
        calc S.image e ⊆ OddPart ↔ S.image e ⊆ OddPart.image e := by rw [ho1]
          _ ↔ S ⊆ OddPart := hsub_img S OddPart
      rw [h1, h2]
    · have h1 : S.image e ⊆ EvenPart ↔ S ⊆ OddPart := by
        calc S.image e ⊆ EvenPart ↔ S.image e ⊆ OddPart.image e := by rw [ho1]
          _ ↔ S ⊆ OddPart := hsub_img S OddPart
      have h2 : S.image e ⊆ OddPart ↔ S ⊆ EvenPart := by
        calc S.image e ⊆ OddPart ↔ S.image e ⊆ EvenPart.image e := by rw [he1]
          _ ↔ S ⊆ EvenPart := hsub_img S EvenPart
      rw [h1, h2]; exact or_comm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_eq]; exact hc.certA
  · intro S hadmS hS4 hnpS T hadmT hT3 hcomp
    exact hc.certB (S.image e) ((isAdmissibleMask_of_dihedral he S).mpr hadmS)
      (by rw [Finset.card_image_of_injective _ e.injective, hS4])
      (fun h => hnpS ((hpure_iff S).mp h))
      (T.image e) ((isAdmissibleMask_of_dihedral he T).mpr hadmT)
      (by rw [Finset.card_image_of_injective _ e.injective, hT3])
      ((isCompatible_of_iso e S T).mpr hcomp)
  · intro S hadmS hS4 hpS
    have hC := hc.certC (S.image e) ((isAdmissibleMask_of_dihedral he S).mpr hadmS)
      (by rw [Finset.card_image_of_injective _ e.injective, hS4])
      ((hpure_iff S).mpr hpS)
    dsimp only at hC ⊢
    obtain ⟨huniq, hcomp_same, hind_opp, hie, hfull⟩ := hC
    have hp_match : ∀ b : Bool, (S ⊆ EvenPart ↔ (if b then S.image e ⊆ EvenPart else S.image e ⊆ OddPart)) → True := fun _ _ => trivial
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro S' hadmS' hS'4
      have heq := huniq (S'.image e) ((isAdmissibleMask_of_dihedral he S').mpr hadmS')
        (by rw [Finset.card_image_of_injective _ e.injective, hS'4])
      ext x; constructor <;> intro hx
      · have : e x ∈ S.image e := heq ▸ Finset.mem_image_of_mem e hx
        obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp this; rwa [← e.injective hye]
      · have : e x ∈ S'.image e := heq.symm ▸ Finset.mem_image_of_mem e hx
        obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp this; rwa [← e.injective hye]
    · intro T hadmT hT3 hcomp
      have hTs := hcomp_same (T.image e) ((isAdmissibleMask_of_dihedral he T).mpr hadmT)
        (by rw [Finset.card_image_of_injective _ e.injective, hT3])
        ((isCompatible_of_iso e S T).mpr hcomp)
      rcases hparts with ⟨he1, ho1⟩ | ⟨he1, ho1⟩
      · by_cases h : S ⊆ EvenPart
        · have h' : S.image e ⊆ EvenPart := by rw [← he1]; exact Finset.image_subset_image h
          simp only [h, h', ↓reduceIte] at hTs ⊢; rw [← he1, hsub_img] at hTs; exact hTs
        · have h' : ¬ (S.image e ⊆ EvenPart) := fun hx => h (by rw [← he1, hsub_img] at hx; exact hx)
          simp only [h, h', ↓reduceIte] at hTs ⊢; rw [← ho1, hsub_img] at hTs; exact hTs
      · by_cases h : S ⊆ EvenPart
        · have h' : ¬ (S.image e ⊆ EvenPart) := by
            intro hx
            have hSodd : S ⊆ OddPart := by rw [← ho1, hsub_img] at hx; exact hx
            obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have h1 := (Finset.mem_filter.mp (h hxS)).2
            have h2 := (Finset.mem_filter.mp (hSodd hxS)).2; omega
          simp only [h, h', ↓reduceIte] at hTs ⊢; rw [← he1, hsub_img] at hTs; exact hTs
        · have hSodd : S ⊆ OddPart := hpS.resolve_left h
          have h' : S.image e ⊆ EvenPart := by rw [← ho1]; exact Finset.image_subset_image hSodd
          simp only [h, h', ↓reduceIte] at hTs ⊢; rw [← ho1, hsub_img] at hTs; exact hTs
    · rcases hparts with ⟨he1, ho1⟩ | ⟨he1, ho1⟩
      · by_cases h : S ⊆ EvenPart
        · have h' : S.image e ⊆ EvenPart := by rw [← he1]; exact Finset.image_subset_image h
          simp only [h, h', ↓reduceIte] at hind_opp ⊢
          intro u hu v hv hadj
          exact hind_opp (e u) (by rw [← ho1]; exact Finset.mem_image_of_mem e hu)
            (e v) (by rw [← ho1]; exact Finset.mem_image_of_mem e hv) (by change H.Adj (e.symm (e u)) (e.symm (e v)); simpa using hadj)
        · have h' : ¬ (S.image e ⊆ EvenPart) := fun hx => h (by rw [← he1, hsub_img] at hx; exact hx)
          simp only [h, h', ↓reduceIte] at hind_opp ⊢
          intro u hu v hv hadj
          exact hind_opp (e u) (by rw [← he1]; exact Finset.mem_image_of_mem e hu)
            (e v) (by rw [← he1]; exact Finset.mem_image_of_mem e hv) (by change H.Adj (e.symm (e u)) (e.symm (e v)); simpa using hadj)
      · by_cases h : S ⊆ EvenPart
        · have h' : ¬ (S.image e ⊆ EvenPart) := by
            intro hx; have hSodd : S ⊆ OddPart := by rw [← ho1, hsub_img] at hx; exact hx
            obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have h1 := (Finset.mem_filter.mp (h hxS)).2; have h2 := (Finset.mem_filter.mp (hSodd hxS)).2; omega
          simp only [h, h', ↓reduceIte] at hind_opp ⊢
          intro u hu v hv hadj
          exact hind_opp (e u) (by rw [← ho1]; exact Finset.mem_image_of_mem e hu)
            (e v) (by rw [← ho1]; exact Finset.mem_image_of_mem e hv) (by change H.Adj (e.symm (e u)) (e.symm (e v)); simpa using hadj)
        · have hSodd : S ⊆ OddPart := hpS.resolve_left h
          have h' : S.image e ⊆ EvenPart := by rw [← ho1]; exact Finset.image_subset_image hSodd
          simp only [h, h', ↓reduceIte] at hind_opp ⊢
          intro u hu v hv hadj
          exact hind_opp (e u) (by rw [← he1]; exact Finset.mem_image_of_mem e hu)
            (e v) (by rw [← he1]; exact Finset.mem_image_of_mem e hv) (by change H.Adj (e.symm (e u)) (e.symm (e v)); simpa using hadj)
    · rw [← hie]
      refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpS, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem e h1, Finset.mem_image_of_mem e h2⟩,
          by change H.Adj (e.symm (e p.1)) (e.symm (e p.2)); simpa using hadj⟩
      · intro p1 _ p2 _ h; exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
      · intro q hq
        obtain ⟨hqS, hadj⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqS
        obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h2
        refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, Prod.ext hae hbe⟩
        rw [← hae, ← hbe] at hadj
        change H.Adj (e.symm (e a)) (e.symm (e b)) at hadj; simpa using hadj
    · refine hfull.trans_eq ?_
      refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
      · intro v hv
        obtain ⟨_, hvnot, hfall⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => hvnot (by simpa using Finset.mem_image_of_mem e hmem), ?_⟩
        intro u hu
        have ha := hfall (e u) (Finset.mem_image_of_mem e hu)
        change H.Adj (e.symm v) (e.symm (e u)) at ha; simpa using ha
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro u hu
        obtain ⟨_, hunot, hfall⟩ := Finset.mem_filter.mp hu
        refine ⟨e u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => hunot (by obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hmem; rwa [← e.injective hye]), ?_⟩, e.symm_apply_apply u⟩
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        change H.Adj (e.symm (e u)) (e.symm (e x)); simpa using hfall x hx
  · -- Cert D1
    intro hk16 S hadmS hS3 hnpS T hadmT hT3 hcomp
    exact hc.certD1 (hcard_eq ▸ hk16)
      (S.image e) ((isAdmissibleMask_of_dihedral he S).mpr hadmS)
      (by rw [Finset.card_image_of_injective _ e.injective, hS3])
      (fun h => hnpS ((hpure_iff S).mp h))
      (T.image e) ((isAdmissibleMask_of_dihedral he T).mpr hadmT)
      (by rw [Finset.card_image_of_injective _ e.injective, hT3])
      ((isCompatible_of_iso e S T).mpr hcomp)
  · -- Cert D2
    intro S hadmS hS3 hnpS ⟨T0, hadmT0, hT03, hpT0, hcomp0⟩ X Y hX hY
    have hD2 := hc.certD2 (S.image e) ((isAdmissibleMask_of_dihedral he S).mpr hadmS)
      (by rw [Finset.card_image_of_injective _ e.injective, hS3])
      (fun h => hnpS ((hpure_iff S).mp h))
      ⟨T0.image e, (isAdmissibleMask_of_dihedral he T0).mpr hadmT0,
        by rw [Finset.card_image_of_injective _ e.injective, hT03],
        (hpure_iff T0).mpr hpT0, (isCompatible_of_iso e S T0).mpr hcomp0⟩
      (X.image e) (Y.image e)
      (hX.elim (fun h => Or.inl (congrArg _ h)) (fun ⟨a, b, c⟩ => Or.inr ⟨(isAdmissibleMask_of_dihedral he X).mpr a,
        by rw [Finset.card_image_of_injective _ e.injective, b], (isCompatible_of_iso e S X).mpr c⟩))
      (hY.elim (fun h => Or.inl (congrArg _ h)) (fun ⟨a, b, c⟩ => Or.inr ⟨(isAdmissibleMask_of_dihedral he Y).mpr a,
        by rw [Finset.card_image_of_injective _ e.injective, b], (isCompatible_of_iso e S Y).mpr c⟩))
    obtain ⟨i, hiX, hiY⟩ := hD2
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hiX
    refine ⟨x, hxX, ?_⟩
    rcases hiY with h2 | h8
    · obtain ⟨y, hyY, hye⟩ := Finset.mem_image.mp h2
      have hd2 := (he.2.2.1 x y).mp (Or.inl (by simpa using congrArg Fin.val hye.symm))
      rcases hd2 with h2' | h8'
      · left; exact (Fin.ext h2' : ⟨(x.val + 2) % 10, _⟩ = y) ▸ hyY
      · right; exact (Fin.ext h8' : ⟨(x.val + 8) % 10, _⟩ = y) ▸ hyY
    · obtain ⟨y, hyY, hye⟩ := Finset.mem_image.mp h8
      have hd2 := (he.2.2.1 x y).mp (Or.inr (by simpa using congrArg Fin.val hye.symm))
      rcases hd2 with h2' | h8'
      · left; exact (Fin.ext h2' : ⟨(x.val + 2) % 10, _⟩ = y) ▸ hyY
      · right; exact (Fin.ext h8' : ⟨(x.val + 8) % 10, _⟩ = y) ▸ hyY
  · -- Cert E1
    rintro ⟨L, hadmL, hL3, hLe⟩ ⟨M, hadmM, hM3, hMo⟩
    have hE1 : ∃ I0 I1 : Finset (Fin 10), I0 ⊆ EvenPart ∧ I1 ⊆ OddPart ∧
        (∀ u ∈ I0, ∀ v ∈ I0, ¬ (H.comap e.symm).Adj u v) ∧
        (∀ u ∈ I1, ∀ v ∈ I1, ¬ (H.comap e.symm).Adj u v) ∧ 8 ≤ I0.card + I1.card := by
      rcases hparts with ⟨he1, ho1⟩ | ⟨he1, ho1⟩
      · exact hc.certE1
          ⟨L.image e, (isAdmissibleMask_of_dihedral he L).mpr hadmL, by rw [Finset.card_image_of_injective _ e.injective, hL3], by rw [← he1]; exact Finset.image_subset_image hLe⟩
          ⟨M.image e, (isAdmissibleMask_of_dihedral he M).mpr hadmM, by rw [Finset.card_image_of_injective _ e.injective, hM3], by rw [← ho1]; exact Finset.image_subset_image hMo⟩
      · exact hc.certE1
          ⟨M.image e, (isAdmissibleMask_of_dihedral he M).mpr hadmM, by rw [Finset.card_image_of_injective _ e.injective, hM3], by rw [← ho1]; exact Finset.image_subset_image hMo⟩
          ⟨L.image e, (isAdmissibleMask_of_dihedral he L).mpr hadmL, by rw [Finset.card_image_of_injective _ e.injective, hL3], by rw [← he1]; exact Finset.image_subset_image hLe⟩
    obtain ⟨I0, I1, h0e, h1o, hi0, hi1, hsum⟩ := hE1
    rcases hparts with ⟨he1, ho1⟩ | ⟨he1, ho1⟩
    · refine ⟨I0.image e.symm, I1.image e.symm, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy' := h0e hy; rw [← he1] at hy'; obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hy'
        rw [← hze, e.symm_apply_apply]; exact hz
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy' := h1o hy; rw [← ho1] at hy'; obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hy'
        rw [← hze, e.symm_apply_apply]; exact hz
      · intro u hu v hv hadj
        obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hv
        exact hi0 u1 hu1 v1 hv1 hadj
      · intro u hu v hv hadj
        obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hv
        exact hi1 u1 hu1 v1 hv1 hadj
      · rw [Finset.card_image_of_injective _ e.symm.injective, Finset.card_image_of_injective _ e.symm.injective]; exact hsum
    · refine ⟨I1.image e.symm, I0.image e.symm, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy' := h1o hy; rw [← he1] at hy'; obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hy'
        rw [← hze, e.symm_apply_apply]; exact hz
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy' := h0e hy; rw [← ho1] at hy'; obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hy'
        rw [← hze, e.symm_apply_apply]; exact hz
      · intro u hu v hv hadj
        obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hv
        exact hi1 u1 hu1 v1 hv1 hadj
      · intro u hu v hv hadj
        obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hv
        exact hi0 u1 hu1 v1 hv1 hadj
      · rw [Finset.card_image_of_injective _ e.symm.injective, Finset.card_image_of_injective _ e.symm.injective]; omega
  · -- Cert E2
    rintro ⟨L, hadmL, hL3, hLe⟩ ⟨M, hadmM, hM3, hMo⟩ hk17
    have hE2 :
        (∀ S : Finset (Fin 10), IsAdmissibleMask (H.comap e.symm) S → S.card = 2 → IsPureMask S →
          ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ HasSimplePathOfLen (H.comap e.symm) 6 u v) ∧
        (18 ≤ (H.comap e.symm).edgeFinset.card → ∀ S : Finset (Fin 10), IsAdmissibleMask (H.comap e.symm) S → S.card = 2 → IsPureMask S) ∧
        (∀ S1 S2 : Finset (Fin 10),
          IsAdmissibleMask (H.comap e.symm) S1 → S1.card = 2 → ¬ IsPureMask S1 →
          IsAdmissibleMask (H.comap e.symm) S2 → S2.card = 2 → ¬ IsPureMask S2 → S1 = S2) ∧
        (∀ S : Finset (Fin 10), IsAdmissibleMask (H.comap e.symm) S → S.card = 2 → ¬ IsPureMask S →
          ∃ i : Fin 5, S = {⟨i.val, by omega⟩, ⟨i.val + 5, by omega⟩}) := by
      rcases hparts with ⟨he1, ho1⟩ | ⟨he1, ho1⟩
      · exact hc.certE2
          ⟨L.image e, (isAdmissibleMask_of_dihedral he L).mpr hadmL, by rw [Finset.card_image_of_injective _ e.injective, hL3], by rw [← he1]; exact Finset.image_subset_image hLe⟩
          ⟨M.image e, (isAdmissibleMask_of_dihedral he M).mpr hadmM, by rw [Finset.card_image_of_injective _ e.injective, hM3], by rw [← ho1]; exact Finset.image_subset_image hMo⟩
          (hcard_eq ▸ hk17)
      · exact hc.certE2
          ⟨M.image e, (isAdmissibleMask_of_dihedral he M).mpr hadmM, by rw [Finset.card_image_of_injective _ e.injective, hM3], by rw [← ho1]; exact Finset.image_subset_image hMo⟩
          ⟨L.image e, (isAdmissibleMask_of_dihedral he L).mpr hadmL, by rw [Finset.card_image_of_injective _ e.injective, hL3], by rw [← he1]; exact Finset.image_subset_image hLe⟩
          (hcard_eq ▸ hk17)
    obtain ⟨hp6, hno18, huniq2, hant⟩ := hE2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hadmS hS2 hpS
      obtain ⟨u, hu, v, hv, hne, hp⟩ := hp6 (S.image e) ((isAdmissibleMask_of_dihedral he S).mpr hadmS)
        (by rw [Finset.card_image_of_injective _ e.injective, hS2]) ((hpure_iff S).mpr hpS)
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
      have hp' := hasSimplePathOfLen_of_iso (pushGraphIso H e) hp
      have hap : ∀ x : Fin 10, (pushGraphIso H e) (e x) = x := fun x => e.symm_apply_apply x
      rw [hap, hap] at hp'
      exact ⟨u0, hu0, v0, hv0, fun h => hne (congrArg e h), hp'⟩
    · intro hk18 S hadmS hS2
      exact (hpure_iff S).mp (hno18 (hcard_eq ▸ hk18) (S.image e)
        ((isAdmissibleMask_of_dihedral he S).mpr hadmS) (by rw [Finset.card_image_of_injective _ e.injective, hS2]))
    · intro S1 S2 h1 h12 hnp1 h2 h22 hnp2
      have heq := huniq2 (S1.image e) (S2.image e)
        ((isAdmissibleMask_of_dihedral he S1).mpr h1) (by rw [Finset.card_image_of_injective _ e.injective, h12]) (fun h => hnp1 ((hpure_iff S1).mp h))
        ((isAdmissibleMask_of_dihedral he S2).mpr h2) (by rw [Finset.card_image_of_injective _ e.injective, h22]) (fun h => hnp2 ((hpure_iff S2).mp h))
      ext x; constructor <;> intro hx
      · obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem e hx); rwa [← e.injective hye]
      · obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem e hx); rwa [← e.injective hye]
    · intro S hadmS hS2 hnpS
      obtain ⟨i, hSeq⟩ := hant (S.image e) ((isAdmissibleMask_of_dihedral he S).mpr hadmS)
        (by rw [Finset.card_image_of_injective _ e.injective, hS2]) (fun h => hnpS ((hpure_iff S).mp h))
      set a := e.symm ⟨i.val, by omega⟩
      set b := e.symm ⟨i.val + 5, by omega⟩
      have hab : (a.val + 5) % 10 = b.val := (he.2.2.2 a b).mp (by
        simp only [a, b, Equiv.apply_symm_apply]; omega)
      have hS_ab : S = {a, b} := by
        ext x; constructor
        · intro hx
          have hmem : e x ∈ ({⟨i.val, by omega⟩, ⟨i.val + 5, by omega⟩} : Finset (Fin 10)) := hSeq ▸ Finset.mem_image_of_mem e hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h2
          · left; apply e.injective; rw [h1]; simp [a]
          · right; apply e.injective; rw [h2]; simp [b]
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · have hmem : e a ∈ S.image e := by rw [hSeq]; simp [a]
            obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hmem; rwa [← e.injective hye]
          · have hmem : e b ∈ S.image e := by rw [hSeq]; simp [b]
            obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hmem; rwa [← e.injective hye]
      have ha10 : a.val < 10 := a.isLt
      have hb10 : b.val < 10 := b.isLt
      by_cases ha5 : a.val < 5
      · refine ⟨⟨a.val, ha5⟩, ?_⟩
        rw [hS_ab]
        have h1 : (⟨a.val, by omega⟩ : Fin 10) = a := Fin.ext rfl
        have h2 : (⟨a.val + 5, by omega⟩ : Fin 10) = b := Fin.ext (by dsimp; omega)
        rw [h1, h2]
      · have hb5 : b.val < 5 := by omega
        refine ⟨⟨b.val, hb5⟩, ?_⟩
        rw [hS_ab, Finset.pair_comm]
        have h1 : (⟨b.val, by omega⟩ : Fin 10) = b := Fin.ext rfl
        have h2 : (⟨b.val + 5, by omega⟩ : Fin 10) = a := Fin.ext (by dsimp; omega)
        rw [h1, h2]

/-- **MASTER CERTIFICATE 8.2 / 8.3 THEOREM (`c10_certificates_AE`):**
    Every `C_9`-free supergraph of `C_{10}` on `Fin 10` is either `IsRegularForExpansion H`
    or satisfies all Certificates A–E (`ExceptionalCertsAE H`). -/
theorem c10_certificates_AE {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hcyc : ∀ i : Fin 10, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hno9 : ¬ (cycleGraph 9 ⊑ H)) :
    IsRegularForExpansion H ∨ ExceptionalCertsAE H := by
  rcases c10_classification hcyc hno9 with hreg | ⟨idx, hidx, e, he, hmask1, hcyc1⟩
  · exact Or.inl hreg
  · right
    have hno9_1 : ¬ (cycleGraph 9 ⊑ H.comap e.symm) := fun h => hno9 ((isContained_of_iso (pushGraphIso H e)).mp h)
    exact exceptionalCertsAE_of_dihedral he (certAE_of_exc hcyc1 hno9_1 hidx hmask1)


end R3C9C10Bridge
