module

public import OffDiagTrilogy.C11Multiplicity

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Local
open Cert
set_option maxHeartbeats 2000000

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {f : Fin 13 → V}
  {x : V} {t : Test} {L : List V}

lemma deg_places (c : Cyc G S f) (t : Test) (x : V) :
    deg G ((places t).image f) x =
      ((mask G f x).filter (fun i => i ∈ t.far)).card := by
  rw [deg_image G f c.inj,mask,filter_image,card_image_of_injective _ Fin.val_injective]
  simp only [places,filter_filter,and_comm]

/-- Each selected vertex is treated separately from the possible fourth vertex. -/
theorem test_degree (c : Cyc G S f) (no : Shorter G S 13)
    (ht : t ∈ tests) (len : L.length = 3) (cp : Copies G S f L t.A)
    (hx : x ∈ S \ verts f) :
    deg G ((places t).image f) x + deg G (verts f) x ≤ 4 := by
  have q := test_verified ht
  simp only [testCheck,Bool.and_eq_true,decide_eq_true_eq] at q
  rw [deg_places c,← mask_card c]
  by_cases h : x ∈ L
  · rw [← (cp.2 _ h).2]
    have hd : (t.A.toFinset.filter (fun i => i ∈ t.far)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i hi e => ?_
      have hc := List.all_eq_true.mp q.1.2.1 i (List.mem_toFinset.mp hi)
      simp [e] at hc
    rw [hd,card_empty,zero_add]
    exact (List.toFinset_card_le (l := t.A)).trans q.1.2.2
  · have cert : pairsOK 13 L.length t.A t.other = true := by rw [len]; exact q.1.1.1.1
    obtain ⟨T,nd,he,u⟩ := explore_other c no cp hx h cert q.2
    have eq : (T.toFinset.filter (fun i => i ∈ t.far)) =
        (T.filter t.far.contains).toFinset := by ext; simp
    rw [← he,eq,List.toFinset_card_of_nodup (nd.filter _),List.toFinset_card_of_nodup nd,add_comm]
    exact of_decide_eq_true u

/-- The incidences include two rim edges per selected vertex. A chord internal
to the test set contributes separately at both ends. -/
theorem test_internal (c : Cyc G S f) (no : Shorter G S 13)
    (ht : t ∈ tests) (len : L.length = 3) (cp : Copies G S f L t.A) :
    crossEdges G ((places t).image f) (verts f) ≤ charge t := by
  have q := test_verified ht
  simp only [testCheck,Bool.and_eq_true] at q
  rw [charge,crossEdges_eq_sum_deg,sum_image c.inj.injOn]
  apply sum_le_sum
  intro i _
  change deg G (verts f) (f i) ≤ _
  rw [verts,deg_image G f c.inj]
  apply card_le_card
  intro j hj
  have h := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,fun e => h.ne (congrArg f e),
    chord_sound c no cp len q.1.1.1.2 _ _ h⟩

theorem test_inequality (c : Cyc G S f) (no : Shorter G S 13)
    (ht : t ∈ tests) (len : L.length = 3) (cp : Copies G S f L t.A)
    (δ : ℕ) (md : ∀ x ∈ S, δ ≤ deg G S x) :
    let U := S \ verts f
    let X := crossEdges G U (verts f)
    (δ*2 + X ≤ 6 + 4*U.card) ∨ (δ*5 + X ≤ 16 + 4*U.card) := by
  intro U X
  let T := (places t).image f
  have ts : T ⊆ S := image_subset_iff.mpr fun i _ => c.mem i
  have lb : T.card * δ ≤ crossEdges G T S := by
    rw [crossEdges_eq_sum_deg]
    simpa using (sum_le_sum (fun v h => md v (ts h)) :
      ∑ _ ∈ T, δ ≤ ∑ v ∈ T, deg G S v)
  have ub : crossEdges G U T + X ≤ 4*U.card := by
    unfold X
    rw [crossEdges_eq_sum_deg,crossEdges_eq_sum_deg,← sum_add_distrib]
    simpa [mul_comm] using (sum_le_sum (fun v h => test_degree c no ht len cp (x := v) h) :
      ∑ v ∈ U, (deg G T v + deg G (verts f) v) ≤ ∑ _ ∈ U, 4)
  have split := crossEdges_union_right G (S := T) (disjoint_sdiff : Disjoint (verts f) U)
  have un : verts f ∪ U = S := union_sdiff_of_subset c.sub
  rw [un,crossEdges_comm G T U] at split
  have inner : crossEdges G T (verts f) ≤ charge t := test_internal c no ht len cp
  have q := test_verified ht
  simp only [testCheck,Bool.and_eq_true,decide_eq_true_eq] at q
  have card : T.card = (places t).card := card_image_of_injective _ c.inj
  rcases q.1.1.2 with ⟨a,b⟩|⟨a,b⟩
  · rw [card,a] at lb; omega
  · rw [card,a] at lb; omega

end C11Extremal.Local
