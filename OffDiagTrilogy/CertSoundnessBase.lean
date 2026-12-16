module

public import Mathlib

@[expose] public section

/-!
# Shared Stock Lean 4.33.1 Soundness Infrastructure for Finite Cycle Certificates

Provides reusable, zero-`sorry`, zero-`native_decide` soundness bridges (strictly
`[propext, Classical.choice, Quot.sound]`) shared by:
- `ChordTableBridge.lean` (`C_{11}`–`C_{14}` chord tables from `ChordTableCert.lean`)
- `C10CertBridge.lean` (all `2,364` `C_9`-free `C_{10}` graphs & Certs A–E from `C10CertData.lean`)
-/

namespace R3C9CertBase

open SimpleGraph

/-! ## 1. Simple paths and `cycleGraph` construction -/

/-- A simple path in `H` is a duplicate-free list with consecutive edges in `H`. -/
def IsSimplePath {V : Type*} (H : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ L.IsChain H.Adj

lemma isChain_iff_getElem {V : Type*} {R : V → V → Prop} (L : List V) :
    L.IsChain R ↔ ∀ (i : ℕ) (hi : i + 1 < L.length), R L[i] L[i + 1] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, ht⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact ht j (by simp only [List.length_cons] at hi ⊢; omega)
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
        have h1 := h (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        simp only [List.getElem_cons_succ] at h1
        exact h1

/-- Build `cycleGraph m ⊑ H` from a simple path `L` of length `m ≥ 3` whose endpoints are adjacent. -/
lemma cycleGraph_of_simplePath_and_edge {V : Type*} {H : SimpleGraph V}
    {L : List V} {m : ℕ} (hP : IsSimplePath H L) (hLlen : L.length = m) (hm : 3 ≤ m)
    (hclose : H.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega))) :
    cycleGraph m ⊑ H := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk1 : 1 ≤ k := by omega
  let f : Fin (k + 2) → V := fun i => L[i.val]'(by omega)
  have hinj : Function.Injective f := by
    intro a b hab
    have hfin : (⟨a.val, by omega⟩ : Fin L.length) = ⟨b.val, by omega⟩ :=
      List.nodup_iff_injective_get.mp hP.1 hab
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
  have hadj_step : ∀ i : Fin (k + 2), H.Adj (f i) (f ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < k + 2
    · have hmod : (i.val + 1) % (k + 2) = i.val + 1 := Nat.mod_eq_of_lt hlt
      have h1 : f ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ = L[i.val + 1]'(by omega) := by
        simp only [f, hmod]
      rw [h1]
      exact (isChain_iff_getElem L).mp hP.2 i.val (by omega)
    · have heq : i.val = L.length - 1 := by omega
      have hmod : (i.val + 1) % (k + 2) = 0 := by
        have : i.val + 1 = k + 2 := by omega
        rw [this, Nat.mod_self]
      have h0 : f ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ = L[0]'(by omega) := by
        simp only [f, hmod]
      have hi : f i = L[L.length - 1]'(by omega) := by simp only [f, heq]
      rw [h0, hi]
      exact hclose
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [SimpleGraph.cycleGraph_adj] at hab
  have h1v : (1 : Fin (k + 2)).val = 1 := by
    change 1 % (k + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hab' : b.val = (a.val + 1) % (k + 2) ∨ a.val = (b.val + 1) % (k + 2) := by
    rcases hab with h1 | h2
    · right
      have hsub : a = b + 1 := by
        have := congrArg (· + b) h1; simpa [sub_add_cancel, add_comm] using this
      have hv := congrArg Fin.val hsub
      change a.val = (b.val + (1 : Fin (k + 2)).val) % (k + 2) at hv
      rw [h1v] at hv; exact hv
    · left
      have hsub : b = a + 1 := by
        have := congrArg (· + a) h2; simpa [sub_add_cancel, add_comm] using this
      have hv := congrArg Fin.val hsub
      change b.val = (a.val + (1 : Fin (k + 2)).val) % (k + 2) at hv
      rw [h1v] at hv; exact hv
  rcases hab' with h1 | h2
  · have hb : b = ⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := Fin.ext h1
    rw [hb]; exact hadj_step a
  · have ha : a = ⟨(b.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
    rw [ha]; exact (hadj_step b).symm

/-- Graph isomorphism preserves `cycleGraph k ⊑ ·`. -/
lemma isContained_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : cycleGraph k ⊑ G ↔ cycleGraph k ⊑ H := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨e.toHom.comp c.toHom, e.injective.comp c.injective⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨e.symm.toHom.comp c.toHom, e.symm.injective.comp c.injective⟩⟩

/-- Every graph isomorphism `e : G ≃g H` preserves `edgeFinset.card`. -/
lemma edgeFinset_card_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_edgeFinset] at hx ⊢
    induction x using Sym2.ind with
    | _ u v =>
      simpa [Sym2.map_mk] using e.map_rel_iff.mpr hx
  · intro x1 _ x2 _ h
    exact (Sym2.map.injective e.injective) h
  · intro y hy
    refine ⟨Sym2.map e.symm y, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at hy ⊢
      induction y using Sym2.ind with
      | _ u v =>
        simpa [Sym2.map_mk] using e.symm.map_rel_iff.mpr hy
    · simp [Sym2.map_map]

/-! ## 2. Generic GMP-`Nat` path witness checkers and soundness -/

def checkPathStepsN (N adj : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _w, cur, _seen, dst => cur == dst
  | rem + 1, w, cur, seen, dst =>
    let nxt := w &&& 15
    nxt < N && !(seen.testBit nxt) && adj.testBit (N * cur + nxt) &&
      checkPathStepsN N adj rem (w >>> 4) nxt (seen ||| (1 <<< nxt)) dst

def checkPathN (N adj w edges u0 uEnd : Nat) : Bool :=
  let cur := w &&& 15
  cur == u0 && cur < N && checkPathStepsN N adj edges (w >>> 4) cur (1 <<< cur) uEnd

lemma testBit_one_shiftLeft_self (k : Nat) : (1 <<< k).testBit k = true := by
  rw [Nat.testBit_shiftLeft]
  simp

lemma testBit_or_one_shiftLeft_self (seen k : Nat) : (seen ||| (1 <<< k)).testBit k = true := by
  rw [Nat.testBit_or, testBit_one_shiftLeft_self, Bool.or_true]

lemma testBit_or_eq_false_left {a b k : Nat} (h : (a ||| b).testBit k = false) :
    a.testBit k = false := by
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
  exact h.1

lemma testBit_or_eq_true_left {a b k : Nat} (h : a.testBit k = true) :
    (a ||| b).testBit k = true := by
  rw [Nat.testBit_or, h, Bool.true_or]

lemma checkPathStepsN_sound {N : ℕ} {H : SimpleGraph (Fin N)} {adj : Nat}
    (hadj : ∀ a b : Fin N, adj.testBit (N * a.val + b.val) = true → H.Adj a b) :
    ∀ (rem w cur seen dst : Nat) (hcur : cur < N),
      seen.testBit cur = true →
      checkPathStepsN N adj rem w cur seen dst = true →
      ∃ L : List (Fin N),
        IsSimplePath H L ∧
        ∃ hlen : L.length = rem + 1,
          (∀ v ∈ L, v.val = cur ∨ seen.testBit v.val = false) ∧
          L[0]'(by omega) = ⟨cur, hcur⟩ ∧
          (L[rem]'(by omega)).val = dst := by
  intro rem
  induction rem with
  | zero =>
    intro w cur seen dst hcur _hseen hchk
    simp only [checkPathStepsN, beq_iff_eq] at hchk
    refine ⟨[⟨cur, hcur⟩], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl, ?_, rfl, hchk⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    left; exact congrArg Fin.val hv
  | succ rem ih =>
    intro w cur seen dst hcur hseen hchk
    simp only [checkPathStepsN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hnxt, hnotseen⟩, hedge⟩, hrec⟩ := hchk
    set nxt := w &&& 15
    have hseen' : (seen ||| (1 <<< nxt)).testBit nxt = true := testBit_or_one_shiftLeft_self seen nxt
    obtain ⟨L', hP', hlen', hfresh', hhd', hlast'⟩ := ih (w >>> 4) nxt (seen ||| (1 <<< nxt)) dst hnxt hseen' hrec
    have hcur_not_in : ⟨cur, hcur⟩ ∉ L' := by
      intro hmem
      rcases hfresh' ⟨cur, hcur⟩ hmem with hcn | hfs
      · dsimp at hcn
        rw [hcn] at hseen
        exact Bool.false_ne_true (hnotseen.symm.trans hseen)
      · exact Bool.false_ne_true (hfs.symm.trans (testBit_or_eq_true_left hseen))
    have hadj_cn : H.Adj ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ := hadj ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ hedge
    have hchain : (⟨cur, hcur⟩ :: L').IsChain H.Adj := by
      rw [isChain_iff_getElem]
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhd']
        exact hadj_cn
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (isChain_iff_getElem L').mp hP'.2 j (by simp only [List.length_cons] at hi; omega)
    refine ⟨⟨cur, hcur⟩ :: L', ⟨List.nodup_cons.mpr ⟨hcur_not_in, hP'.1⟩, hchain⟩,
      by simp [hlen'], ?_, rfl, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · left; rfl
      · right
        rcases hfresh' v hv' with hvn | hfs
        · rw [hvn]; exact hnotseen
        · exact testBit_or_eq_false_left hfs
    · simp only [List.getElem_cons_succ]
      exact hlast'

/-- Soundness of `checkPathN`: produces an explicit simple path of `edges` edges from `u0` to `uEnd`. -/
lemma checkPathN_sound {N : ℕ} {H : SimpleGraph (Fin N)} {adj w edges u0 uEnd : Nat}
    (hadj : ∀ a b : Fin N, adj.testBit (N * a.val + b.val) = true → H.Adj a b)
    (hchk : checkPathN N adj w edges u0 uEnd = true) :
    ∃ (hu0 : u0 < N) (L : List (Fin N)),
      IsSimplePath H L ∧
      ∃ hlen : L.length = edges + 1,
        L[0]'(by omega) = ⟨u0, hu0⟩ ∧
        (L[edges]'(by omega)).val = uEnd := by
  simp only [checkPathN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨hcur_eq, hcur_lt⟩, hsteps⟩ := hchk
  have hu0 : u0 < N := hcur_eq ▸ hcur_lt
  rw [hcur_eq] at hsteps
  obtain ⟨L, hP, hlen, _, hhd, hlast⟩ :=
    checkPathStepsN_sound hadj edges (w >>> 4) u0 (1 <<< u0) uEnd hu0 (testBit_one_shiftLeft_self u0) hsteps
  exact ⟨hu0, L, hP, hlen, hhd, hlast⟩

/-- Soundness of `checkPath8OmitSteps` (8-edge path in `Fin 10` omitting vertex `vOm`). -/
def checkPath8OmitStepsN (adj : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _w, cur, seen, dst, vOm => cur == dst && !(seen.testBit vOm)
  | rem + 1, w, cur, seen, dst, vOm =>
    let nxt := w &&& 15
    nxt < 10 && !(seen.testBit nxt) && adj.testBit (10 * cur + nxt) &&
      checkPath8OmitStepsN adj rem (w >>> 4) nxt (seen ||| (1 <<< nxt)) dst vOm

def checkPath8OmitN (adj w u0 uEnd vOm : Nat) : Bool :=
  let cur := w &&& 15
  cur == u0 && cur < 10 && checkPath8OmitStepsN adj 8 (w >>> 4) cur (1 <<< cur) uEnd vOm

lemma checkPath8OmitStepsN_sound {H : SimpleGraph (Fin 10)} {adj : Nat}
    (hadj : ∀ a b : Fin 10, adj.testBit (10 * a.val + b.val) = true → H.Adj a b) :
    ∀ (rem w cur seen dst vOm : Nat) (hcur : cur < 10),
      seen.testBit cur = true →
      checkPath8OmitStepsN adj rem w cur seen dst vOm = true →
      seen.testBit vOm = false ∧
      ∃ L : List (Fin 10),
        IsSimplePath H L ∧
        ∃ hlen : L.length = rem + 1,
          (∀ v ∈ L, v.val = cur ∨ seen.testBit v.val = false) ∧
          (∀ v ∈ L, v.val ≠ vOm) ∧
          L[0]'(by omega) = ⟨cur, hcur⟩ ∧
          (L[rem]'(by omega)).val = dst := by
  intro rem
  induction rem with
  | zero =>
    intro w cur seen dst vOm hcur hseen hchk
    simp only [checkPath8OmitStepsN, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨hdst, hvom⟩ := hchk
    refine ⟨hvom, [⟨cur, hcur⟩], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl, ?_, ?_, rfl, hdst⟩
    · intro v hv; simp only [List.mem_singleton] at hv; left; exact congrArg Fin.val hv
    · intro v hv hveq
      simp only [List.mem_singleton] at hv
      have hcv : cur = vOm := by rw [← hveq, hv]
      rw [hcv] at hseen
      exact Bool.false_ne_true (hvom.symm.trans hseen)
  | succ rem ih =>
    intro w cur seen dst vOm hcur hseen hchk
    simp only [checkPath8OmitStepsN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hnxt, hnotseen⟩, hedge⟩, hrec⟩ := hchk
    set nxt := w &&& 15
    have hseen' : (seen ||| (1 <<< nxt)).testBit nxt = true := testBit_or_one_shiftLeft_self seen nxt
    obtain ⟨hvom', L', hP', hlen', hfresh', hno_vom', hhd', hlast'⟩ :=
      ih (w >>> 4) nxt (seen ||| (1 <<< nxt)) dst vOm hnxt hseen' hrec
    have hvom : seen.testBit vOm = false := testBit_or_eq_false_left hvom'
    have hcur_ne_vom : cur ≠ vOm := by
      intro h; rw [h] at hseen; exact Bool.false_ne_true (hvom.symm.trans hseen)
    have hcur_not_in : ⟨cur, hcur⟩ ∉ L' := by
      intro hmem
      rcases hfresh' ⟨cur, hcur⟩ hmem with hcn | hfs
      · dsimp at hcn; rw [hcn] at hseen; exact Bool.false_ne_true (hnotseen.symm.trans hseen)
      · exact Bool.false_ne_true (hfs.symm.trans (testBit_or_eq_true_left hseen))
    have hadj_cn : H.Adj ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ := hadj ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ hedge
    have hchain : (⟨cur, hcur⟩ :: L').IsChain H.Adj := by
      rw [isChain_iff_getElem]
      intro i hi
      cases i with
      | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhd']; exact hadj_cn
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (isChain_iff_getElem L').mp hP'.2 j (by simp only [List.length_cons] at hi; omega)
    refine ⟨hvom, ⟨cur, hcur⟩ :: L', ⟨List.nodup_cons.mpr ⟨hcur_not_in, hP'.1⟩, hchain⟩,
      by simp [hlen'], ?_, ?_, rfl, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · left; rfl
      · right
        rcases hfresh' v hv' with hvn | hfs
        · rw [hvn]; exact hnotseen
        · exact testBit_or_eq_false_left hfs
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hcur_ne_vom
      · exact hno_vom' v hv'
    · simp only [List.getElem_cons_succ]; exact hlast'

lemma checkPath8OmitN_sound {H : SimpleGraph (Fin 10)} {adj w u0 uEnd vOm : Nat}
    (hadj : ∀ a b : Fin 10, adj.testBit (10 * a.val + b.val) = true → H.Adj a b)
    (hchk : checkPath8OmitN adj w u0 uEnd vOm = true) :
    ∃ (hu0 : u0 < 10) (L : List (Fin 10)),
      IsSimplePath H L ∧
      ∃ hlen : L.length = 9,
        (∀ v ∈ L, v.val ≠ vOm) ∧
        L[0]'(by omega) = ⟨u0, hu0⟩ ∧
        (L[8]'(by omega)).val = uEnd := by
  simp only [checkPath8OmitN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨hcur_eq, hcur_lt⟩, hsteps⟩ := hchk
  have hu0 : u0 < 10 := hcur_eq ▸ hcur_lt
  rw [hcur_eq] at hsteps
  obtain ⟨_, L, hP, hlen, _, hno_vom, hhd, hlast⟩ :=
    checkPath8OmitStepsN_sound hadj 8 (w >>> 4) u0 (1 <<< u0) uEnd vOm hu0 (testBit_one_shiftLeft_self u0) hsteps
  exact ⟨hu0, L, hP, hlen, hno_vom, hhd, hlast⟩

/-! ## 3. 12-vertex two-external-vertex compatibility graph `adjoinTwo` and `checkCompatC9` soundness -/

/-- Auxiliary 12-vertex graph obtained by adjoining vertex `10` adjacent to `S` and vertex `11` adjacent to `T` to `H : SimpleGraph (Fin 10)`. -/
def adjoinTwo (H : SimpleGraph (Fin 10)) (S T : Finset (Fin 10)) : SimpleGraph (Fin 12) where
  Adj a b :=
    if ha : a.val < 10 then
      if hb : b.val < 10 then H.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else if b.val = 10 then ⟨a.val, ha⟩ ∈ S
      else ⟨a.val, ha⟩ ∈ T
    else if hb : b.val < 10 then
      if a.val = 10 then ⟨b.val, hb⟩ ∈ S
      else ⟨b.val, hb⟩ ∈ T
    else False
  symm := ⟨fun a b h => by
    by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10 <;> simp [ha, hb] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun a => by
    by_cases ha : a.val < 10 <;> simp [ha]⟩

def edge12N (adj smS smT a b : Nat) : Bool :=
  if a < 10 && b < 10 then adj.testBit (10 * a + b)
  else if a == 10 && b < 10 then smS.testBit b
  else if b == 10 && a < 10 then smS.testBit a
  else if a == 11 && b < 10 then smT.testBit b
  else if b == 11 && a < 10 then smT.testBit a
  else false

def checkCompatStepsN (adj smS smT v0 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _w, cur, _seen => edge12N adj smS smT cur v0
  | rem + 1, w, cur, seen =>
    let nxt := w &&& 15
    nxt < 12 && !(seen.testBit nxt) && edge12N adj smS smT cur nxt &&
      checkCompatStepsN adj smS smT v0 rem (w >>> 4) nxt (seen ||| (1 <<< nxt))

def checkCompatC9N (adj smS smT w : Nat) : Bool :=
  let v0 := w &&& 15
  v0 < 12 && checkCompatStepsN adj smS smT v0 8 (w >>> 4) v0 (1 <<< v0)

lemma edge12N_sound {H : SimpleGraph (Fin 10)} {S T : Finset (Fin 10)} {adj smS smT : Nat}
    (hadj : ∀ a b : Fin 10, adj.testBit (10 * a.val + b.val) = true → H.Adj a b)
    (hS : ∀ a : Fin 10, smS.testBit a.val = true → a ∈ S)
    (hT : ∀ a : Fin 10, smT.testBit a.val = true → a ∈ T)
    (a b : Fin 12) (he : edge12N adj smS smT a.val b.val = true) :
    (adjoinTwo H S T).Adj a b := by
  unfold edge12N at he
  unfold adjoinTwo
  dsimp only
  by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
  · simp [ha, hb] at he ⊢
    exact hadj ⟨a.val, ha⟩ ⟨b.val, hb⟩ he
  · have hb_cases : b.val = 10 ∨ b.val = 11 := by omega
    rcases hb_cases with hb10 | hb11
    · simp [ha, hb10] at he ⊢
      exact hS ⟨a.val, ha⟩ he
    · simp [ha, hb11] at he ⊢
      exact hT ⟨a.val, ha⟩ he
  · have ha_cases : a.val = 10 ∨ a.val = 11 := by omega
    rcases ha_cases with ha10 | ha11
    · simp [hb, ha10] at he ⊢
      exact hS ⟨b.val, hb⟩ he
    · simp [hb, ha11] at he ⊢
      exact hT ⟨b.val, hb⟩ he
  · have : a.val ≥ 10 ∧ b.val ≥ 10 := by omega
    simp [ha, hb] at he

lemma checkCompatStepsN_sound {H : SimpleGraph (Fin 10)} {S T : Finset (Fin 10)} {adj smS smT : Nat}
    (hadj : ∀ a b : Fin 10, adj.testBit (10 * a.val + b.val) = true → H.Adj a b)
    (hS : ∀ a : Fin 10, smS.testBit a.val = true → a ∈ S)
    (hT : ∀ a : Fin 10, smT.testBit a.val = true → a ∈ T)
    (v0 : Fin 12) :
    ∀ (rem w cur seen : Nat) (hcur : cur < 12),
      seen.testBit cur = true →
      checkCompatStepsN adj smS smT v0.val rem w cur seen = true →
      ∃ L : List (Fin 12),
        IsSimplePath (adjoinTwo H S T) L ∧
        ∃ hlen : L.length = rem + 1,
          (∀ v ∈ L, v.val = cur ∨ seen.testBit v.val = false) ∧
          L[0]'(by omega) = ⟨cur, hcur⟩ ∧
          (adjoinTwo H S T).Adj (L[rem]'(by omega)) v0 := by
  intro rem
  induction rem with
  | zero =>
    intro w cur seen hcur _ hchk
    simp only [checkCompatStepsN] at hchk
    refine ⟨[⟨cur, hcur⟩], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl, ?_, rfl, ?_⟩
    · intro v hv; simp only [List.mem_singleton] at hv; left; exact congrArg Fin.val hv
    · exact edge12N_sound hadj hS hT ⟨cur, hcur⟩ v0 hchk
  | succ rem ih =>
    intro w cur seen hcur hseen hchk
    simp only [checkCompatStepsN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hnxt, hnotseen⟩, hedge⟩, hrec⟩ := hchk
    set nxt := w &&& 15
    have hseen' : (seen ||| (1 <<< nxt)).testBit nxt = true := testBit_or_one_shiftLeft_self seen nxt
    obtain ⟨L', hP', hlen', hfresh', hhd', hclose'⟩ := ih (w >>> 4) nxt (seen ||| (1 <<< nxt)) hnxt hseen' hrec
    have hcur_not_in : ⟨cur, hcur⟩ ∉ L' := by
      intro hmem
      rcases hfresh' ⟨cur, hcur⟩ hmem with hcn | hfs
      · dsimp at hcn; rw [hcn] at hseen; exact Bool.false_ne_true (hnotseen.symm.trans hseen)
      · exact Bool.false_ne_true (hfs.symm.trans (testBit_or_eq_true_left hseen))
    have hadj_cn : (adjoinTwo H S T).Adj ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ :=
      edge12N_sound hadj hS hT ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ hedge
    have hchain : (⟨cur, hcur⟩ :: L').IsChain (adjoinTwo H S T).Adj := by
      rw [isChain_iff_getElem]
      intro i hi
      cases i with
      | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhd']; exact hadj_cn
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (isChain_iff_getElem L').mp hP'.2 j (by simp only [List.length_cons] at hi; omega)
    refine ⟨⟨cur, hcur⟩ :: L', ⟨List.nodup_cons.mpr ⟨hcur_not_in, hP'.1⟩, hchain⟩,
      by simp [hlen'], ?_, rfl, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · left; rfl
      · right
        rcases hfresh' v hv' with hvn | hfs
        · rw [hvn]; exact hnotseen
        · exact testBit_or_eq_false_left hfs
    · simp only [List.getElem_cons_succ]; exact hclose'

lemma checkCompatC9N_sound {H : SimpleGraph (Fin 10)} {S T : Finset (Fin 10)} {adj smS smT w : Nat}
    (hadj : ∀ a b : Fin 10, adj.testBit (10 * a.val + b.val) = true → H.Adj a b)
    (hS : ∀ a : Fin 10, smS.testBit a.val = true → a ∈ S)
    (hT : ∀ a : Fin 10, smT.testBit a.val = true → a ∈ T)
    (hchk : checkCompatC9N adj smS smT w = true) :
    cycleGraph 9 ⊑ adjoinTwo H S T := by
  simp only [checkCompatC9N, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hv0, hsteps⟩ := hchk
  set v0 : Fin 12 := ⟨w &&& 15, hv0⟩
  obtain ⟨L, hP, hlen, _, hhd, hclose⟩ :=
    checkCompatStepsN_sound hadj hS hT v0 8 (w >>> 4) v0.val (1 <<< v0.val) hv0
      (testBit_one_shiftLeft_self v0.val) hsteps
  exact cycleGraph_of_simplePath_and_edge hP hlen (by omega) (by simpa [hlen, hhd] using hclose)

/-! ## 4. Forbidden short chords on a shortest long cycle `C_N` (`N ≥ 10`) -/

/-- If `H : SimpleGraph (Fin N)` contains the cycle `i ~ (i+1)%N` and avoids `cycleGraph k`
    for all `9 ≤ k < N`, then any chord `u ~ v` with `u.val < v.val` satisfies either
    `v.val - u.val ∈ {1, N - 1}` (cycle edge) OR `N - 7 ≤ v.val - u.val ∧ v.val - u.val ≤ 7`. -/
lemma chord_dist_allowed {N : ℕ} (hN : 10 ≤ N) {H : SimpleGraph (Fin N)}
    (hcyc : ∀ i : Fin N, H.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩)
    (hno : ∀ k : ℕ, 9 ≤ k → k < N → ¬ (cycleGraph k ⊑ H))
    {u v : Fin N} (huv : u.val < v.val) (hadj : H.Adj u v) :
    v.val - u.val = 1 ∨ v.val - u.val = N - 1 ∨ (N - 7 ≤ v.val - u.val ∧ v.val - u.val ≤ 7) := by
  -- Helper: a cyclic arc of `m` vertices (`9 ≤ m < N`) starting at `s` with chord from `s + m - 1` to `s` gives `cycleGraph m ⊑ H`.
  have harc : ∀ (s m : ℕ), 9 ≤ m → m < N →
      H.Adj ⟨(s + (m - 1)) % N, Nat.mod_lt _ (by omega)⟩ ⟨s % N, Nat.mod_lt _ (by omega)⟩ → False := by
    intro s m hm9 hmN hch
    let L : List (Fin N) := (List.range m).map (fun t => ⟨(s + t) % N, Nat.mod_lt _ (by omega)⟩)
    have hLlen : L.length = m := by simp [L]
    have hLnd : L.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have hv : (s + a) % N = (s + b) % N := congrArg Fin.val hab
      have hsub : (s + a) % N = (s + b) % N := hv
      -- Since `a, b < m < N`, `(s + a) % N = (s + b) % N → a = b`!
      have h1 : N * ((s + a) / N) + (s + a) % N = s + a := Nat.div_add_mod _ _
      have h2 : N * ((s + b) / N) + (s + b) % N = s + b := Nat.div_add_mod _ _
      have hdiff : N * ((s + a) / N) + b = N * ((s + b) / N) + a := by omega
      have hq : (s + a) / N = (s + b) / N := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : N * ((s + a) / N + 1) ≤ N * ((s + b) / N) := Nat.mul_le_mul_left N hlt
          nlinarith
        · have : N * ((s + b) / N + 1) ≤ N * ((s + a) / N) := Nat.mul_le_mul_left N hgt
          nlinarith
      rw [hq] at hdiff; omega
    have hLch : L.IsChain H.Adj := by
      rw [isChain_iff_getElem]
      intro i hi
      rw [hLlen] at hi
      simp only [L, List.getElem_map, List.getElem_range]
      have hstep : ((s + i) % N + 1) % N = (s + (i + 1)) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfin : (⟨(s + (i + 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨((s + i) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext hstep.symm
      rw [hfin]
      exact hcyc ⟨(s + i) % N, Nat.mod_lt _ (by omega)⟩
    have hclose : H.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      simp only [L, hLlen, List.getElem_map, List.getElem_range, Nat.add_zero]
      exact hch
    exact hno m hm9 hmN (cycleGraph_of_simplePath_and_edge ⟨hLnd, hLch⟩ hLlen (by omega) hclose)
  by_contra hbad
  push Not at hbad
  obtain ⟨hne1, hneN1, hmid⟩ := hbad
  have hd_ge2 : 2 ≤ v.val - u.val := by omega
  have hd_le : v.val - u.val ≤ N - 2 := by omega
  by_cases hlow : v.val - u.val < N - 7
  · -- Shorter arc is `u → v` of length `d = v - u ∈ [2, N - 8]`; longer arc `v → u` has `m = N - d + 1 ∈ [9, N - 1]` vertices!
    have hm9 : 9 ≤ N - (v.val - u.val) + 1 := by omega
    have hmN : N - (v.val - u.val) + 1 < N := by omega
    have hend : (v.val + (N - (v.val - u.val) + 1 - 1)) % N = u.val := by
      have : v.val + (N - (v.val - u.val) + 1 - 1) = u.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have hstart : v.val % N = v.val := Nat.mod_eq_of_lt v.isLt
    exact harc v.val (N - (v.val - u.val) + 1) hm9 hmN (by
      have h1 : (⟨(v.val + (N - (v.val - u.val) + 1 - 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = u := Fin.ext hend
      have h2 : (⟨v.val % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = v := Fin.ext hstart
      rw [h1, h2]; exact hadj)
  · -- `v.val - u.val ≥ N - 7`, so `hmid` forces `v.val - u.val ≥ 8`; arc `u → v` has `m = v - u + 1 ∈ [9, N - 1]` vertices!
    have hgt7 : 7 < v.val - u.val := hmid (by omega)
    have hm9 : 9 ≤ v.val - u.val + 1 := by omega
    have hmN : v.val - u.val + 1 < N := by omega
    have hend : (u.val + (v.val - u.val + 1 - 1)) % N = v.val := by
      have : u.val + (v.val - u.val + 1 - 1) = v.val := by omega
      rw [this, Nat.mod_eq_of_lt v.isLt]
    have hstart : u.val % N = u.val := Nat.mod_eq_of_lt u.isLt
    exact harc u.val (v.val - u.val + 1) hm9 hmN (by
      have h1 : (⟨(u.val + (v.val - u.val + 1 - 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = v := Fin.ext hend
      have h2 : (⟨u.val % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = u := Fin.ext hstart
      rw [h1, h2]; exact hadj.symm)

/-! ## 5. Dihedral permutations on `Fin N` -/

def dPermFun (N : ℕ) (hN : 0 < N) (r : ℕ) (flip : Bool) (i : Fin N) : Fin N :=
  if flip then ⟨(r + N - i.val) % N, Nat.mod_lt _ hN⟩
  else ⟨(r + i.val) % N, Nat.mod_lt _ hN⟩

def dPermInvFun (N : ℕ) (hN : 0 < N) (r : ℕ) (flip : Bool) (i : Fin N) : Fin N :=
  if flip then ⟨(r + N - i.val) % N, Nat.mod_lt _ hN⟩
  else ⟨(i.val + N - r % N) % N, Nat.mod_lt _ hN⟩

lemma mod_add_cancel {N a b c : ℕ} (ha : a < N) (hb : b < N)
    (h : (a + c) % N = (b + c) % N) : a = b := by
  have h1 : N * ((a + c) / N) + (a + c) % N = a + c := Nat.div_add_mod _ _
  have h2 : N * ((b + c) / N) + (b + c) % N = b + c := Nat.div_add_mod _ _
  have hdiff : N * ((a + c) / N) + b = N * ((b + c) / N) + a := by omega
  have hq : (a + c) / N = (b + c) / N := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : N * ((a + c) / N + 1) ≤ N * ((b + c) / N) := Nat.mul_le_mul_left N hlt
      nlinarith
    · have : N * ((b + c) / N + 1) ≤ N * ((a + c) / N) := Nat.mul_le_mul_left N hgt
      nlinarith
  rw [hq] at hdiff; omega

lemma dPerm_left_inv {N : ℕ} (hN : 0 < N) (r : ℕ) (flip : Bool) (i : Fin N) :
    dPermInvFun N hN r flip (dPermFun N hN r flip i) = i := by
  ext
  cases flip
  · simp only [dPermFun, dPermInvFun, Bool.false_eq_true, ↓reduceIte]
    have hlt := Nat.mod_lt r hN
    have h1 : (r + i.val) % N + N - r % N = ((r + i.val) % N + (N - r % N)) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv := Nat.div_add_mod r N
    have h2 : r + i.val + (N - r % N) = i.val + (r / N + 1) * N := by
      have : (r / N + 1) * N = N * (r / N) + N := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  · simp only [dPermFun, dPermInvFun, ↓reduceIte]
    have hlt1 : (r + N - i.val) % N < N := Nat.mod_lt _ hN
    have hmod_sum : ((r + N - (r + N - i.val) % N) % N + (r + N - i.val) % N) % N =
        (i.val + (r + N - i.val) % N) % N := by
      have hL : r + N - (r + N - i.val) % N + (r + N - i.val) % N = r + N := by omega
      have hR : i.val + (r + N - i.val) = r + N := by omega
      calc ((r + N - (r + N - i.val) % N) % N + (r + N - i.val) % N) % N
          = (r + N - (r + N - i.val) % N + (r + N - i.val) % N) % N := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (r + N) % N := by rw [hL]
        _ = (i.val + (r + N - i.val)) % N := by rw [hR]
        _ = (i.val + (r + N - i.val) % N) % N := by
            rw [Nat.add_mod i.val, Nat.mod_eq_of_lt i.isLt, Nat.add_mod i.val, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
    exact mod_add_cancel (Nat.mod_lt _ hN) i.isLt hmod_sum

lemma dPerm_right_inv {N : ℕ} (hN : 0 < N) (r : ℕ) (flip : Bool) (i : Fin N) :
    dPermFun N hN r flip (dPermInvFun N hN r flip i) = i := by
  cases flip
  · ext
    simp only [dPermFun, dPermInvFun, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hlt := Nat.mod_lt r hN
    have hdiv := Nat.div_add_mod r N
    have h2 : r + (i.val + N - r % N) = i.val + (r / N + 1) * N := by
      have : (r / N + 1) * N = N * (r / N) + N := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  · exact dPerm_left_inv hN r true i

def dPerm (N : ℕ) (hN : 0 < N) (r : ℕ) (flip : Bool) : Equiv.Perm (Fin N) where
  toFun := dPermFun N hN r flip
  invFun := dPermInvFun N hN r flip
  left_inv := dPerm_left_inv hN r flip
  right_inv := dPerm_right_inv hN r flip

/-- Pushing a graph `H` forward along a permutation `e` (`H.comap e.symm`) is isomorphic to `H`. -/
def pushGraphIso {V : Type*} (H : SimpleGraph V) (e : Equiv.Perm V) :
    H.comap e.symm ≃g H where
  toEquiv := e.symm
  map_rel_iff' := Iff.rfl

/-- Dihedral permutations preserve the base cycle `i ~ (i+1) % N`. -/
lemma dPerm_preserves_cycle {N : ℕ} (hN : 2 ≤ N) (r : ℕ) (flip : Bool)
    {H : SimpleGraph (Fin N)}
    (hcyc : ∀ i : Fin N, H.Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩) :
    ∀ i : Fin N, (H.comap (dPerm N (by omega) r flip).symm).Adj i ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  intro i
  change H.Adj (dPermInvFun N (by omega) r flip i)
    (dPermInvFun N (by omega) r flip ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩)
  cases flip
  · simp only [dPermInvFun, Bool.false_eq_true, ↓reduceIte]
    have hlt := Nat.mod_lt r (by omega : 0 < N)
    have hmod : (((i.val + 1) % N) + N - r % N) % N = ((i.val + N - r % N) % N + 1) % N := by
      have hL : (i.val + 1) % N + N - r % N = (i.val + 1) % N + (N - r % N) := by omega
      rw [hL, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((i.val + N - r % N) % N), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hfin : (⟨((i.val + 1) % N + N - r % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        ⟨((i.val + N - r % N) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
    rw [hfin]
    exact hcyc _
  · simp only [dPermInvFun, ↓reduceIte]
    have hmod : (r + N - i.val) % N = ((r + N - (i.val + 1) % N) % N + 1) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases hi : i.val + 1 < N
      · rw [Nat.mod_eq_of_lt hi]
        congr 1; omega
      · have hieq : i.val + 1 = N := by omega
        rw [hieq, Nat.mod_self, Nat.sub_zero]
        have h1 : r + N - i.val = r + 1 := by omega
        have h2 : r + N + 1 = (r + 1) + N := by omega
        rw [h1, h2, Nat.add_mod_right]
    have hfin : (⟨(r + N - i.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        ⟨((r + N - (i.val + 1) % N) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
    rw [hfin]
    exact (hcyc ⟨(r + N - (i.val + 1) % N) % N, Nat.mod_lt _ (by omega)⟩).symm

/-! ## 6. Clean bitmask & edge-counting helpers -/

lemma foldl_add_boole_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).foldl (fun acc k => if p k then acc + 1 else acc) 0 =
    ((Finset.range n).filter (fun k => p k = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
    cases hp : p n
    · simp
    · simp

lemma foldl_or_testBit_range (n : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    ∀ init : ℕ,
    ((List.range n).foldl (fun acc k => acc ||| f k) init).testBit b =
    (init.testBit b || (List.range n).any (fun k => (f k).testBit b)) := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.testBit_or, ih, List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

lemma foldl_or_if_testBit_range (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (b : ℕ) :
    ∀ init : ℕ,
    ((List.range n).foldl (fun acc k => if p k then acc ||| f k else acc) init).testBit b =
    (init.testBit b || (List.range n).any (fun k => p k && (f k).testBit b)) := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases hp : p n
    · simp [ih]
    · simp [Nat.testBit_or, ih, Bool.or_assoc]

/-- Count `H.edgeFinset.card` via ordered upper-triangular pairs `(u, v)` with `u < v`. -/
lemma edgeFinset_card_eq_upper_pairs {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    H.edgeFinset.card =
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.val < p.2.val ∧ H.Adj p.1 p.2)).card := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_edgeFinset]
    exact (Finset.mem_filter.mp hp).2.2
  · intro p1 hp1 p2 hp2 h
    have hlt1 := (Finset.mem_filter.mp hp1).2.1
    have hlt2 := (Finset.mem_filter.mp hp2).2.1
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have : p1.1.val = p2.2.val := congrArg Fin.val h1
      have : p1.2.val = p2.1.val := congrArg Fin.val h2
      omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := H.ne_of_adj he
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, he⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, show v.val < u.val by omega, he.symm⟩, Sym2.eq_swap⟩


end R3C9CertBase
