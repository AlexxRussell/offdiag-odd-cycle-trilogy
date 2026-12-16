module

public import OffDiagTrilogy.C11DenseGeometry
public import OffDiagTrilogy.C11PathCover

@[expose] public section

/-!
# Prescribed-endpoint paths in a dense six-by-six seed

The missing cross edges pull back along bijections with the rectangle.
Disjointness of the sides makes the lift of a simple path injective.
-/

open SimpleGraph
namespace C11Extremal
open SeedPaths

private lemma exists_bij_01 (u v : Fin 6) (huv : u ≠ v) :
    ∃ σ : Fin 6 ≃ Fin 6, σ 0 = u ∧ σ 1 = v := by
  let τ1 := Equiv.swap (0 : Fin 6) u
  let w := τ1.symm v
  have hw0 : w ≠ 0 := by
    intro h; apply huv
    have := congrArg τ1 h
    simpa [τ1, w] using this.symm
  let τ2 := Equiv.swap (1 : Fin 6) w
  refine ⟨τ2.trans τ1, ?_, ?_⟩
  · have h01 : (0 : Fin 6) ≠ 1 := by decide
    simp [Equiv.trans_apply, τ2, Equiv.swap_apply_of_ne_of_ne h01 hw0.symm, τ1]
  · simp [Equiv.trans_apply, τ2, w]

private lemma lift_seed_path {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hdAB : 32 ≤ ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card)
    (eA : Idx ≃ {x // x ∈ A}) (eB : Idx ≃ {x // x ∈ B})
    {k : ℕ} {t : Vertex} (h : ∀ M : Finset Edge, M.card ≤ 4 → Avoids k t M) :
    let lift : Vertex → V := Sum.elim (fun p => (eA p).val) (fun q => (eB q).val)
    HasSimplePathIn G (A ∪ B) k (eA 0).val (lift t) := by
  intro lift
  let missing : Finset (Fin 6 × Fin 6) :=
    Finset.univ.filter (fun pq => ¬ G.Adj (eA pq.1).val (eB pq.2).val)
  have hmiss_card : missing.card ≤ 4 := by
    let present : Finset (Fin 6 × Fin 6) :=
      Finset.univ.filter (fun pq => G.Adj (eA pq.1).val (eB pq.2).val)
    have htot : present.card + missing.card = 36 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6 × Fin 6)))
        (fun pq => G.Adj (eA pq.1).val (eB pq.2).val)
      simpa [present, missing] using this
    have hpres_ge : 32 ≤ present.card := by
      have hbij : present.card = ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card := by
        refine Finset.card_bij (fun pq _ => ((eA pq.1).val, (eB pq.2).val)) ?_ ?_ ?_
        · intro pq hpq
          rw [Finset.mem_filter] at hpq ⊢
          exact ⟨Finset.mem_product.mpr ⟨(eA pq.1).2, (eB pq.2).2⟩, hpq.2⟩
        · intro p1 _ p2 _ heq
          rw [Prod.mk.injEq] at heq
          exact Prod.ext (eA.injective (Subtype.ext heq.1)) (eB.injective (Subtype.ext heq.2))
        · intro ab hab
          rw [Finset.mem_filter, Finset.mem_product] at hab
          refine ⟨(eA.symm ⟨ab.1, hab.1.1⟩, eB.symm ⟨ab.2, hab.1.2⟩), ?_, by simp⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hab.2⟩
      omega
    omega
  obtain ⟨seq, h0, ht, hinj, hstep⟩ := h missing hmiss_card
  have hlift_inj : Function.Injective lift := by
    intro a b hab
    cases a with
    | inl p1 =>
      cases b with
      | inl p2 => exact congrArg Sum.inl (eA.injective (Subtype.ext hab))
      | inr q2 =>
        dsimp only [lift, Sum.elim] at hab
        exact absurd (hab ▸ (eB q2).2) (Finset.disjoint_left.mp hdisj (eA p1).2)
    | inr q1 =>
      cases b with
      | inl p2 =>
        dsimp only [lift, Sum.elim] at hab
        exact absurd (hab.symm ▸ (eB q1).2) (Finset.disjoint_left.mp hdisj (eA p2).2)
      | inr q2 => exact congrArg Sum.inr (eB.injective (Subtype.ext hab))
  refine ⟨lift ∘ seq, hlift_inj.comp hinj, ?_, ?_, ?_, ?_⟩
  · intro i
    change lift (seq i) ∈ _
    cases seq i with
    | inl p => exact Finset.mem_union_left _ (eA p).2
    | inr q => exact Finset.mem_union_right _ (eB q).2
  · change lift (seq 0) = _
    rw [h0]
    rfl
  · exact congrArg lift ht
  · intro i
    obtain ⟨e, he, hs⟩ := hstep i
    have hg : G.Adj (eA e.1).val (eB e.2).val := by
      by_contra hn
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    change G.Adj (lift (seq i.castSucc)) (lift (seq i.succ))
    unfold SeedPaths.step at hs
    cases h1 : seq i.castSucc <;> cases h2 : seq i.succ <;>
      simp only [h1, h2, SeedPaths.link, Option.some.injEq, reduceCtorEq] at hs
    · subst e; exact hg
    · subst e; exact hg.symm

/-- All four lengths on either side and all four lengths between sides. -/
theorem DenseSeed.corePaths {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Finset V}
    (hs : DenseSeed G P Q) : CorePaths G P Q 2 := by
  obtain ⟨hdisj,hP6,hQ6,hindP,hindQ,hdense⟩ := hs
  have hsame : ∀ (A B : Finset V), Disjoint A B → A.card = 6 → B.card = 6 →
      32 ≤ ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card →
      ∀ k : ℕ, 2 ≤ k → k ≤ 8 → Even k → ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        HasSimplePathIn G (A ∪ B) k u v := by
    intro A B hAB hA6 hB6 hdAB k hk2 hk8 hev u hu v hv huv
    have heA : Fintype.card {x // x ∈ A} = 6 := by simpa using hA6
    have heB : Fintype.card {x // x ∈ B} = 6 := by simpa using hB6
    let eA0 : Fin 6 ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq heA).symm
    let eB : Fin 6 ≃ {x // x ∈ B} := (Fintype.equivFinOfCardEq heB).symm
    obtain ⟨σ, hσ0, hσ1⟩ := exists_bij_01 (eA0.symm ⟨u, hu⟩) (eA0.symm ⟨v, hv⟩)
      (fun h => huv (congrArg Subtype.val (eA0.symm.injective h)))
    let eA : Fin 6 ≃ {x // x ∈ A} := σ.trans eA0
    have hu0 : (eA 0).val = u := by simp [eA, hσ0]
    have hv1 : (eA 1).val = v := by simp [eA, hσ1]
    have hp := lift_seed_path hAB hdAB eA eB (k := k) (t := L 1)
      (fun _ hm => even_paths hm hk2 hk8 hev)
    change HasSimplePathIn G (A ∪ B) k (eA 0).val (eA 1).val at hp
    rwa [hu0, hv1] at hp
  refine ⟨hdisj, hindP, hindQ, hsame P Q hdisj hP6 hQ6 hdense, ?_, ?_⟩
  · intro k hk2 hk8 hev u hu v hv hne
    rw [Finset.union_comm]
    have hdense_sym : 32 ≤ crossEdges G Q P := by rw [crossEdges_comm]; exact hdense
    exact hsame Q P hdisj.symm hQ6 hP6 hdense_sym k hk2 hk8 hev u hu v hv hne
  · intro k hk3 hk9 hodd u hu v hv
    have heP : Fintype.card {x // x ∈ P} = 6 := by simpa using hP6
    have heQ : Fintype.card {x // x ∈ Q} = 6 := by simpa using hQ6
    let eP0 : Fin 6 ≃ {x // x ∈ P} := (Fintype.equivFinOfCardEq heP).symm
    let eQ0 : Fin 6 ≃ {x // x ∈ Q} := (Fintype.equivFinOfCardEq heQ).symm
    let eP : Fin 6 ≃ {x // x ∈ P} := (Equiv.swap (0 : Fin 6) (eP0.symm ⟨u, hu⟩)).trans eP0
    let eQ : Fin 6 ≃ {x // x ∈ Q} := (Equiv.swap (0 : Fin 6) (eQ0.symm ⟨v, hv⟩)).trans eQ0
    have hu0 : (eP 0).val = u := by simp [eP]
    have hv0 : (eQ 0).val = v := by simp [eQ]
    have hp := lift_seed_path hdisj hdense eP eQ (k := k) (t := R 0)
      (fun _ hm => odd_paths hm hk3 hk9 hodd)
    change HasSimplePathIn G (P ∪ Q) k (eP 0).val (eQ 0).val at hp
    rwa [hu0, hv0] at hp

theorem dense_seed_geometry {G : Graph} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 11 ⊑ G))
    (halpha : ∀ I : VS, Ind G I → I.card ≤ 15)
    (hs : ∃ A B : VS, DenseSeed G A B) : DenseGeometry G :=
  dense_geometry hno halpha (fun _ _ h => h.corePaths) hs

end C11Extremal
