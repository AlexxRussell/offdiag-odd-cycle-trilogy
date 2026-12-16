module

public import Mathlib
public import OffDiagTrilogy.ErdosGallaiC9
public import OffDiagTrilogy.SparseBranchB_Core
public import OffDiagTrilogy.ChordTableBridge
public import OffDiagTrilogy.C10CertBridgeAE

@[expose] public section

/-!
# Certificate Hypothesis Instances for Piece 4 (`SparseBranchB`)

Instantiates all three abstract hypothesis interfaces of `SparseBranchB_Core.lean`
completely unconditionally from verified stock Lean `4.33.1` modules:
1. `egHyp_inst : R3C9BranchB.EGHyp` from `R3C9ErdosGallai` (`ErdosGallaiC9.olean`)
2. `chordCertHyp_inst : R3C9BranchB.ChordCertHyp` from `R3C9ChordBridge` (`ChordTableBridge.olean`)
3. `c10CertHyp_inst : R3C9BranchB.C10CertHyp` from `R3C9C10Bridge` (`C10CertBridgeAE.olean`)

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace R3C9BranchB

open SimpleGraph

/-! ## 1. `EGHyp` Instance (Erdős–Gallai & Dirac for `C_{≥ 9}`) -/

theorem egHyp_inst : EGHyp where
  erdos_gallai_c9 := R3C9ErdosGallai.erdos_gallai_c9
  dirac_2conn_cycle_ge_9 := fun H _ hn9 h2c hdeg =>
    R3C9ErdosGallai.dirac_2conn_cycle_ge_9 H hn9 h2c hdeg

/-! ## 2. Path Equivalences (`HasSimplePathIn` ↔ `HasSimplePathOfLen` / `HasPath8Omitting`) -/

private lemma hasSimplePathIn_univ_iff {W : Type} [Fintype W] {H : SimpleGraph W}
    {k : ℕ} {u v : W} :
    HasSimplePathIn H Finset.univ k u v ↔ R3C9ChordBridge.HasSimplePathOfLen H k u v := by
  constructor
  · rintro ⟨f, hinj, _, h0, hk, hadj⟩
    refine ⟨List.ofFn f, ⟨List.nodup_ofFn.mpr hinj, ?_⟩, List.length_ofFn, ?_, ?_⟩
    · rw [R3C9CertBase.isChain_iff_getElem]
      intro i hi
      rw [List.length_ofFn] at hi
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hadj ⟨i, by omega⟩
    · rw [List.getElem_ofFn]; exact h0
    · rw [List.getElem_ofFn]; exact hk
  · rintro ⟨L, ⟨hnd, hch⟩, hlen, h0, hk⟩
    refine ⟨fun i => L[i.val]'(by omega), ?_, fun _ => Finset.mem_univ _, h0, hk, ?_⟩
    · intro a b hab
      have hfin : (⟨a.val, by omega⟩ : Fin L.length) = ⟨b.val, by omega⟩ :=
        List.nodup_iff_injective_get.mp hnd hab
      exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
    · intro i
      exact (R3C9CertBase.isChain_iff_getElem L).mp hch i.val (by omega)

private lemma hasSimplePathIn_erase_8_iff {H : SimpleGraph (Fin 10)} {u v vOm : Fin 10} :
    HasSimplePathIn H (Finset.univ.erase vOm) 8 u v ↔
    R3C9C10Bridge.HasPath8Omitting H u v vOm := by
  constructor
  · rintro ⟨f, hinj, hmem, h0, h8, hadj⟩
    refine ⟨List.ofFn f, ⟨List.nodup_ofFn.mpr hinj, ?_⟩, List.length_ofFn, ?_, ?_, ?_⟩
    · rw [R3C9CertBase.isChain_iff_getElem]
      intro i hi
      rw [List.length_ofFn] at hi
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hadj ⟨i, by omega⟩
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact (Finset.mem_erase.mp (hmem i)).1
    · rw [List.getElem_ofFn]; exact h0
    · rw [List.getElem_ofFn]; exact h8
  · rintro ⟨L, ⟨hnd, hch⟩, hlen, hno, h0, h8⟩
    refine ⟨fun i => L[i.val]'(by omega), ?_, ?_, h0, h8, ?_⟩
    · intro a b hab
      have hfin : (⟨a.val, by omega⟩ : Fin L.length) = ⟨b.val, by omega⟩ :=
        List.nodup_iff_injective_get.mp hnd hab
      exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
    · intro i
      exact Finset.mem_erase.mpr ⟨hno _ (List.getElem_mem _), Finset.mem_univ _⟩
    · intro i
      exact (R3C9CertBase.isChain_iff_getElem L).mp hch i.val (by omega)

private lemma fin_add_one_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    i + 1 = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  change (i.val + (1 : Fin n).val) % n = (i.val + 1) % n
  rw [h1]

/-! ## 3. `ChordCertHyp` Instance (`C_{11}`–`C_{14}` Chord Tables) -/

private lemma chordRow_of_bridge {n a b : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hbr : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ i : Fin n, H.Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) →
      (∀ k : ℕ, 9 ≤ k → k < n → ¬ (cycleGraph k ⊑ H)) →
      H.edgeFinset.card ≤ a ∧
      (b < H.edgeFinset.card →
        ∀ T : Finset (Fin n), T.card = 3 →
          ∃ L : ℕ, 9 ≤ L ∧ L < n ∧ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
            R3C9ChordBridge.HasSimplePathOfLen H (L - 2) u v)) :
    ChordRow n a b := by
  intro H _ hcyc hno
  have hcyc' : ∀ i : Fin n, H.Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro i; rw [← fin_add_one_eq hn i]; exact hcyc i
  obtain ⟨ha, hb⟩ := hbr H hcyc' hno
  refine ⟨ha, ?_⟩
  rintro ⟨T, hT3, hnoP⟩
  by_contra hgt
  obtain ⟨L, hL9, hLn, u, hu, v, hv, hne, hp⟩ := hb (by omega) T hT3
  exact hnoP u hu v hv hne (L - 2) (by omega) (by omega) (hasSimplePathIn_univ_iff.mpr hp)

theorem chordCertHyp_inst : ChordCertHyp where
  chord_table_11 := chordRow_of_bridge (by omega) (fun _ _ => R3C9ChordBridge.chord_table_11)
  chord_table_12 := chordRow_of_bridge (by omega) (fun _ _ => R3C9ChordBridge.chord_table_12)
  chord_table_13 := chordRow_of_bridge (by omega) (fun _ _ => R3C9ChordBridge.chord_table_13)
  chord_table_14 := chordRow_of_bridge (by omega) (fun _ _ => R3C9ChordBridge.chord_table_14)

/-! ## 4. `C10CertHyp` Instance (All `2,364` `C_9`-Free `C_{10}` Graphs & Certs A–E) -/

private lemma part_false_eq_even : part false = R3C9C10Bridge.EvenPart := by decide
private lemma part_true_eq_odd : part true = R3C9C10Bridge.OddPart := by decide

private lemma pure_iff_isPureMask (S : Mask) : Pure S ↔ R3C9C10Bridge.IsPureMask S := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · left; rwa [← part_false_eq_even]
    · right; rwa [← part_true_eq_odd]
  · rintro (h | h)
    · exact ⟨false, by rwa [part_false_eq_even]⟩
    · exact ⟨true, by rwa [part_true_eq_odd]⟩

private lemma parity_eq_iff (i j : I) : parity i = parity j ↔ i.val % 2 = j.val % 2 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma isStep3Free_of_no_p7 {H : Ten}
    (hcyc : ∀ i : I, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    {A : Mask} (hno7 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ HasSimplePathIn H Finset.univ 7 i j) :
    R3C9C10Bridge.IsStep3Free A := by
  intro u hu v hv h3
  have hne : u ≠ v := by
    intro h; subst h; omega
  have hpath7 : HasSimplePathIn H Finset.univ 7 u v := by
    let f : Fin 8 → I := fun t => ⟨(u.val + t.val) % 10, Nat.mod_lt _ (by omega)⟩
    refine ⟨f, ?_, fun _ => Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro a b hab
      have hval := congrArg Fin.val hab
      dsimp [f] at hval
      exact Fin.ext (by omega)
    · apply Fin.ext; dsimp [f]; omega
    · apply Fin.ext; dsimp [f]; omega
    · intro t
      have hnxt : f ⟨t.val + 1, by omega⟩ =
          ⟨((f ⟨t.val, by omega⟩).val + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [f]; omega
      rw [hnxt]
      exact hcyc (f ⟨t.val, by omega⟩)
  exact hno7 u hu v hv hne hpath7

private lemma deg_univ_eq_degree {H : Ten} [DecidableRel H.Adj] (v : I) :
    deg H Finset.univ v = H.degree v := by
  unfold deg
  rw [← H.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma card_erase_eq_sub_ite (A : Mask) (v : I) :
    (A.erase v).card = A.card - (if v ∈ A then 1 else 0) := by
  by_cases hv : v ∈ A
  · simp [hv, Finset.card_erase_of_mem hv]
  · simp [hv]

private lemma admissibleMask_iff {H : Ten} [DecidableRel H.Adj]
    (hcyc : ∀ i : I, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) (A : Mask) :
    AdmissibleMask H A ↔ R3C9C10Bridge.IsAdmissibleMask H A := by
  constructor
  · rintro ⟨hno7, h8⟩
    refine ⟨isStep3Free_of_no_p7 hcyc hno7, ?_, ?_⟩
    · intro u hu v hv hne hp
      exact hno7 u hu v hv hne (hasSimplePathIn_univ_iff.mpr hp)
    · intro vOm hdeg u hu v hv hne hp8
      have hle := h8 u hu v hv hne vOm (hasSimplePathIn_erase_8_iff.mpr hp8)
      rw [card_erase_eq_sub_ite, deg_univ_eq_degree] at hle
      omega
  · rintro ⟨_, hno7, h8⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv hne hp
      exact hno7 u hu v hv hne (hasSimplePathIn_univ_iff.mp hp)
    · intro u hu v hv hne vOm hp8
      rw [card_erase_eq_sub_ite, deg_univ_eq_degree]
      by_contra hlt
      exact h8 vOm (by omega) u hu v hv hne (hasSimplePathIn_erase_8_iff.mp hp8)

private def sumBoolEquivFin12 : I ⊕ Bool ≃ Fin 12 where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr false => ⟨10, by omega⟩
    | .inr true => ⟨11, by omega⟩
  invFun k :=
    if hk : k.val < 10 then .inl ⟨k.val, hk⟩
    else if k.val = 10 then .inr false
    else .inr true
  left_inv x := by
    rcases x with i | b
    · simp [i.isLt]
    · cases b <;> simp
  right_inv k := by
    by_cases hk : k.val < 10
    · simp [hk]
    · by_cases hk10 : k.val = 10
      · simp [hk10]; exact Fin.ext hk10.symm
      · have hk11 : k.val = 11 := by omega
        simp [hk, hk10]; exact Fin.ext hk11.symm

private def adjoinTwoIso (H : Ten) (A B : Mask) :
    adjoinTwo H A B ≃g R3C9CertBase.adjoinTwo H A B where
  toEquiv := sumBoolEquivFin12
  map_rel_iff' := by
    intro x y
    rcases x with i | b1 <;> rcases y with j | b2
    · dsimp only [sumBoolEquivFin12, Equiv.coe_fn_mk, adjoinTwo, R3C9CertBase.adjoinTwo]
      simp only [i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    · cases b2
      · dsimp only [sumBoolEquivFin12, Equiv.coe_fn_mk, adjoinTwo, R3C9CertBase.adjoinTwo]
        simp only [i.isLt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte, Bool.false_eq_true, Fin.eta]
      · dsimp only [sumBoolEquivFin12, Equiv.coe_fn_mk, adjoinTwo, R3C9CertBase.adjoinTwo]
        have h11 : ¬ (11 < 10) := by omega
        have hne : (11 : ℕ) ≠ 10 := by omega
        simp only [i.isLt, h11, hne, ↓reduceDIte, ↓reduceIte, Fin.eta]
    · cases b1
      · dsimp only [sumBoolEquivFin12, Equiv.coe_fn_mk, adjoinTwo, R3C9CertBase.adjoinTwo]
        simp only [j.isLt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte, Bool.false_eq_true, Fin.eta]
      · dsimp only [sumBoolEquivFin12, Equiv.coe_fn_mk, adjoinTwo, R3C9CertBase.adjoinTwo]
        have h11 : ¬ (11 < 10) := by omega
        have hne : (11 : ℕ) ≠ 10 := by omega
        simp only [j.isLt, h11, hne, ↓reduceDIte, ↓reduceIte, Fin.eta]
    · cases b1 <;> cases b2 <;>
        (dsimp only [sumBoolEquivFin12, Equiv.coe_fn_mk, adjoinTwo, R3C9CertBase.adjoinTwo];
         have h10 : ¬ (10 < 10) := by omega;
         have h11 : ¬ (11 < 10) := by omega;
         simp only [h10, h11, ↓reduceDIte])

private lemma compatibleMasks_iff (H : Ten) (A B : Mask) :
    CompatibleMasks H A B ↔ R3C9C10Bridge.IsCompatible H A B := by
  unfold CompatibleMasks R3C9C10Bridge.IsCompatible
  exact not_congr (R3C9CertBase.isContained_of_iso (adjoinTwoIso H A B))

private lemma partner_iff {H : Ten} [DecidableRel H.Adj]
    (hcyc : ∀ i : I, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩) (A B : Mask) :
    Partner H A B ↔
      R3C9C10Bridge.IsAdmissibleMask H B ∧ B.card = 3 ∧ R3C9C10Bridge.IsCompatible H A B := by
  unfold Partner
  rw [admissibleMask_iff hcyc, compatibleMasks_iff]
  tauto

theorem c10CertHyp_inst : C10CertHyp where
  c10_certificates_AE := by
    intro H _ hcyc hno9
    have hcyc' : ∀ i : I, H.Adj i ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ := by
      intro i; rw [← fin_add_one_eq (by omega) i]; exact hcyc i
    rcases R3C9C10Bridge.c10_certificates_AE hcyc' hno9 with hreg | hc
    · left
      refine ⟨?_, ?_⟩
      · intro i j hadj hpar
        exact hreg.1 i j hadj ((parity_eq_iff i j).mp hpar)
      · intro i j hne
        refine ⟨fun hpar => ?_, fun hpar => ?_⟩
        · have ⟨h4, h6⟩ := hreg.2.1 i j hne ((parity_eq_iff i j).mp hpar)
          exact ⟨hasSimplePathIn_univ_iff.mpr h4, hasSimplePathIn_univ_iff.mpr h6⟩
        · have hne_par : i.val % 2 ≠ j.val % 2 := fun h => hpar ((parity_eq_iff i j).mpr h)
          have ⟨h5, h7⟩ := hreg.2.2 i j hne_par
          exact ⟨hasSimplePathIn_univ_iff.mpr h5, hasSimplePathIn_univ_iff.mpr h7⟩
    · right
      refine ⟨hc.certA, ?_, ?_, ?_, ?_⟩
      · -- Cert B
        intro S hS4 hadmS hnpS T hpart
        obtain ⟨hadmT, hT3, hcomp⟩ := (partner_iff hcyc' S T).mp hpart
        exact hc.certB S ((admissibleMask_iff hcyc' S).mp hadmS) hS4
          (fun h => hnpS ((pure_iff_isPureMask S).mpr h)) T hadmT hT3 hcomp
      · -- Cert C
        intro S hS4 hadmS b hSb
        have hadmS' := (admissibleMask_iff hcyc' S).mp hadmS
        have hpS' : R3C9C10Bridge.IsPureMask S := (pure_iff_isPureMask S).mp ⟨b, hSb⟩
        have hC := hc.certC S hadmS' hS4 hpS'
        have hfull_eq : (Finset.univ \ S).filter (fun v => ∀ i ∈ S, H.Adj v i) =
            Finset.univ.filter (fun v : I => v ∉ S ∧ ∀ u ∈ S, H.Adj v u) := by
          ext v; simp
        cases b
        · have hSe : S ⊆ R3C9C10Bridge.EvenPart := by rwa [← part_false_eq_even]
          simp only [hSe, ↓reduceIte] at hC
          refine ⟨?_, ?_, ?_, hC.2.2.2.1, by rw [hfull_eq]; exact hC.2.2.2.2⟩
          · intro T hT4 hadmT; exact hC.1 T ((admissibleMask_iff hcyc' T).mp hadmT) hT4
          · intro u hu v hv; rw [show part (!false) = R3C9C10Bridge.OddPart from part_true_eq_odd] at hu hv
            exact hC.2.2.1 u hu v hv
          · intro T hpart
            obtain ⟨hadmT, hT3, hcomp⟩ := (partner_iff hcyc' S T).mp hpart
            rw [part_false_eq_even]; exact hC.2.1 T hadmT hT3 hcomp
        · have hSo : S ⊆ R3C9C10Bridge.OddPart := by rwa [← part_true_eq_odd]
          have hnot_e : ¬ S ⊆ R3C9C10Bridge.EvenPart := by
            intro hSe
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hx1 := (Finset.mem_filter.mp (hSe hx)).2
            have hx2 := (Finset.mem_filter.mp (hSo hx)).2
            omega
          simp only [hnot_e, ↓reduceIte] at hC
          refine ⟨?_, ?_, ?_, hC.2.2.2.1, by rw [hfull_eq]; exact hC.2.2.2.2⟩
          · intro T hT4 hadmT; exact hC.1 T ((admissibleMask_iff hcyc' T).mp hadmT) hT4
          · intro u hu v hv; rw [show part (!true) = R3C9C10Bridge.EvenPart from part_false_eq_even] at hu hv
            exact hC.2.2.1 u hu v hv
          · intro T hpart
            obtain ⟨hadmT, hT3, hcomp⟩ := (partner_iff hcyc' S T).mp hpart
            rw [part_true_eq_odd]; exact hC.2.1 T hadmT hT3 hcomp
      · -- Cert D
        intro S hS3 hadmS hnpS
        have hadmS' := (admissibleMask_iff hcyc' S).mp hadmS
        have hnpS' : ¬ R3C9C10Bridge.IsPureMask S := fun h => hnpS ((pure_iff_isPureMask S).mpr h)
        refine ⟨?_, ?_⟩
        · intro he16 T hpart
          obtain ⟨hadmT, hT3, hcomp⟩ := (partner_iff hcyc' S T).mp hpart
          exact hc.certD1 he16 S hadmS' hS3 hnpS' T hadmT hT3 hcomp
        · rintro ⟨T0, hpart0, hpT0⟩ X Y hX hY
          obtain ⟨hadmT0, hT03, hcomp0⟩ := (partner_iff hcyc' S T0).mp hpart0
          have hX' : X = S ∨ (R3C9C10Bridge.IsAdmissibleMask H X ∧ X.card = 3 ∧ R3C9C10Bridge.IsCompatible H S X) :=
            hX.imp id (fun h => (partner_iff hcyc' S X).mp h)
          have hY' : Y = S ∨ (R3C9C10Bridge.IsAdmissibleMask H Y ∧ Y.card = 3 ∧ R3C9C10Bridge.IsCompatible H S Y) :=
            hY.imp id (fun h => (partner_iff hcyc' S Y).mp h)
          obtain ⟨i, hiX, hdist⟩ := hc.certD2 S hadmS' hS3 hnpS'
            ⟨T0, hadmT0, hT03, (pure_iff_isPureMask T0).mp hpT0, hcomp0⟩ X Y hX' hY'
          rcases hdist with hj2 | hj8
          · exact ⟨i, hiX, ⟨(i.val + 2) % 10, Nat.mod_lt _ (by omega)⟩, hj2, Or.inl rfl⟩
          · exact ⟨i, hiX, ⟨(i.val + 8) % 10, Nat.mod_lt _ (by omega)⟩, hj8, Or.inr (by dsimp; omega)⟩
      · -- Cert E
        intro L M hL3 hM3 hadmL hadmM hLe hMo
        have hLex : ∃ L' : Mask, R3C9C10Bridge.IsAdmissibleMask H L' ∧ L'.card = 3 ∧ L' ⊆ R3C9C10Bridge.EvenPart :=
          ⟨L, (admissibleMask_iff hcyc' L).mp hadmL, hL3, by rwa [← part_false_eq_even]⟩
        have hMex : ∃ M' : Mask, R3C9C10Bridge.IsAdmissibleMask H M' ∧ M'.card = 3 ∧ M' ⊆ R3C9C10Bridge.OddPart :=
          ⟨M, (admissibleMask_iff hcyc' M).mp hadmM, hM3, by rwa [← part_true_eq_odd]⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨I0, I1, hI0e, hI1o, hi0, hi1, hsum⟩ := hc.certE1 hLex hMex
          exact ⟨I0, by rwa [part_false_eq_even], I1, by rwa [part_true_eq_odd], hi0, hi1, hsum⟩
        · intro he17 Z hZ2 hadmZ
          have hadmZ' := (admissibleMask_iff hcyc' Z).mp hadmZ
          obtain ⟨hp6, hno18, huniq2, hant⟩ := hc.certE2 hLex hMex he17
          refine ⟨?_, ?_⟩
          · intro hpZ i hi j hj hne
            obtain ⟨u, hu, v, hv, huv, hp⟩ := hp6 Z hadmZ' hZ2 ((pure_iff_isPureMask Z).mp hpZ)
            have hZeq : Z = {u, v} := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                have hsub : ({u, v} : Mask) ⊆ Z := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl <;> assumption
                have hcard2 : ({u, v} : Mask).card = 2 := Finset.card_pair huv
                have heq : ({u, v} : Mask) = Z := Finset.eq_of_subset_of_card_le hsub (by omega)
                rwa [heq]
              · rw [Finset.card_pair huv]; omega
            rw [hZeq] at hi hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
            have hp' := hasSimplePathIn_univ_iff.mpr hp
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
            · exact absurd rfl hne
            · exact hp'
            · exact hasSimplePathIn_symm hp'
            · exact absurd rfl hne
          · intro hnpZ
            have hnpZ' : ¬ R3C9C10Bridge.IsPureMask Z := fun h => hnpZ ((pure_iff_isPureMask Z).mpr h)
            have heq17 : H.edgeFinset.card = 17 := by
              by_contra hne17
              exact hnpZ' (hno18 (by omega) Z hadmZ' hZ2)
            refine ⟨heq17, ?_, ?_⟩
            · obtain ⟨k, hZk⟩ := hant Z hadmZ' hZ2 hnpZ'
              intro i hi j hj hne
              rw [hZk] at hi hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · exact absurd rfl hne
              · left; dsimp; omega
              · right; dsimp; omega
              · exact absurd rfl hne
            · intro T hT2 hadmT hnpT
              exact huniq2 T Z ((admissibleMask_iff hcyc' T).mp hadmT) hT2
                (fun h => hnpT ((pure_iff_isPureMask T).mpr h)) hadmZ' hZ2 hnpZ'


end R3C9BranchB
