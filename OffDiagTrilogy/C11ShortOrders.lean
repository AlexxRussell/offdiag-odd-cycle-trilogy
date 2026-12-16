module

public import OffDiagTrilogy.C11Induction
public import OffDiagTrilogy.C11ClassicalKopylov
public import OffDiagTrilogy.C11ClassicalTwelve
public import OffDiagTrilogy.C11BrandtCycles
public import OffDiagTrilogy.C11Cert

@[expose] public section

/-! The small-order argument uses a shortest cycle among *all* cycles
of length at least eleven. This minimisation is local to the base case. -/
open SimpleGraph Finset
namespace C11Extremal
open Brandt
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}

def TwelveEstimate (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ {S : VS} {f : Fin 12 → V}, Cyc G S f → ¬ HasC G S 11 → S.card ≤ 20 →
    edges G S ≤ F0 S.card ∧ (SeedFree G S → edges G S ≤ M S.card)

def LongerEstimate (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ {S : VS} {n : ℕ} {f : Fin n → V}, Cyc G S f → 13 ≤ n → Gap G S n → S.card ≤ 24 →
    4 * edges G (verts f) ≤ n*n ∧ (S.card ≤ 20 → edges G S ≤ M S.card)

theorem shortest_block (hc : TwoOn G S) (nb : ¬ Bip G S) (hn : ¬ HasC G S 11)
    (lo : 11 ≤ S.card) (hi : S.card ≤ 24) :
    edges G S ≤ max (2*S.card+18) (5*S.card-15) ∨
    ∃ n, 12 ≤ n ∧ HasC G S n ∧ Gap G S n := by
  classical
  by_cases h : ∃ n, 11 ≤ n ∧ HasC G S n
  · have q := Nat.find_spec h
    have ne : Nat.find h ≠ 11 := fun e => hn (e ▸ q.2)
    exact .inr ⟨Nat.find h,by omega,q.2,fun k hk lt c => Nat.find_min h lt ⟨hk,c⟩⟩
  exact .inl (kopylov11 G S lo hi hc nb fun k hk c => h ⟨k,hk,c⟩)

theorem dense_cycle_peel (c : Cyc G S f) (lo : 12 ≤ n) (gap : Gap G S n)
    (inside : 4 * edges G (verts f) ≤ n*n) (large : 21 ≤ S.card) (hi : S.card ≤ 24)
    (ih : ∀ T ⊆ S, T.card < S.card → edges G T ≤ F0 T.card) :
    edges G S ≤ F0 S.card := by
  by_contra! he
  have step : S.card/2 + F0 (S.card-1) = F0 S.card := by
    exact (by decide : ∀ t : Fin 25, 21 ≤ t.val →
      t.val/2 + F0 (t.val-1) = F0 t.val) ⟨S.card,by omega⟩ large
  have md (v) (hv : v ∈ S) : S.card/2+1 ≤ deg G S v := by
    have cd := card_erase_of_mem hv
    have pr := ih _ (erase_subset v S) (by omega)
    rw [cd] at pr
    have := erase_edges G hv
    omega
  have lb : (verts f).card * (S.card/2+1) ≤ crossEdges G (verts f) S := by
    rw [crossEdges_eq_sum_deg]
    simpa using (sum_le_sum (fun v hv => md v (c.sub hv)) :
      ∑ _ ∈ verts f, (S.card/2+1) ≤ ∑ v ∈ verts f, deg G S v)
  let U := S \ verts f
  have cut : crossEdges G U (verts f) ≤ U.card * (n/2) :=
    cut_bound G fun _ hx => cut_half c lo gap hx
  have split := crossEdges_union_right G (S := verts f) (disjoint_sdiff : Disjoint (verts f) U)
  have un : verts f ∪ U = S := union_sdiff_of_subset c.sub
  rw [un,crossEdges_comm G (verts f) U] at split
  rw [split,vc c.inj,show crossEdges G (verts f) (verts f) = 2*edges G (verts f) from
    (double G _).symm] at lb
  have order : U.card + n = S.card := by
    unfold U
    simpa [vc c.inj] using card_sdiff_add_card_eq_card c.sub
  have strict := Nat.mul_lt_mul_of_pos_left
    (show S.card < 2*(S.card/2+1) by omega) (show 0 < n by omega)
  have weak := Nat.mul_le_mul_left U.card (show 2*(n/2) ≤ n by omega)
  nlinarith [congrArg (n * ·) order]

theorem unrestricted_of_cycles (twelve : TwelveEstimate G) (longer : LongerEstimate G)
    (hn : ¬ HasC G S 11) (hi : S.card ≤ 24) : edges G S ≤ F0 S.card := by
  refine block_induction (fun A => ¬ HasC G A 11) F0 24
    (fun h t => noCycle_sub h t) F0_small F0_cut ?_ hn hi
  intro A lo hi no hc ih
  obtain ⟨_,k₂,k₅,bip⟩ := F0_base _ lo hi
  by_cases bp : Bip G A
  · have := bp.bound
    omega
  rcases shortest_block hc bp no lo hi with low|⟨n,ln,⟨f,c⟩,gap⟩
  · exact low.trans (max_le k₂ k₅)
  by_cases eq : n = 12
  · subst n
    by_cases h : A.card ≤ 20
    · exact (twelve c no h).1
    · have b := (twelve_bound c no).1
      exact dense_cycle_peel c ln gap (by omega) (by omega) hi ih
  obtain ⟨bound,small⟩ := longer c (by omega) gap hi
  by_cases h : A.card ≤ 20
  · have le : M A.card ≤ F0 A.card := by
      by_cases e : A.card = 20
      · rw [e]; decide
      · simp [F0,show A.card ≤ 19 by omega]
    exact (small h).trans le
  exact dense_cycle_peel c ln gap bound (by omega) hi ih

theorem hereditary_of_cycles (twelve : TwelveEstimate G) (longer : LongerEstimate G)
    (vo : Voss11 G) (late : Late G) (hn : ¬ HasC G S 11)
    (ha : AlphaOn G S) (hs : SeedFree G S) : edges G S ≤ M S.card := by
  have hi : S.card ≤ 41 := by simpa [V] using card_le_univ S
  refine block_induction (fun A => ¬ HasC G A 11 ∧ AlphaOn G A ∧ SeedFree G A) M 41
    (fun h t => ⟨noCycle_sub h.1 t,h.2.1.sub t,h.2.2.sub t⟩)
    M_small M_cut ?_ ⟨hn,ha,hs⟩ hi
  rintro A lo hi ⟨no,alpha,free⟩ hc ih
  by_cases bp : Bip G A
  · exact bp.sparse_bound alpha free
  by_cases small : A.card ≤ 20
  · obtain ⟨_,k₂,k₅⟩ := M_base _ lo small
    rcases shortest_block hc bp no lo (by omega) with low|⟨n,ln,⟨f,c⟩,gap⟩
    · exact low.trans (max_le k₂ k₅)
    by_cases eq : n = 12
    · subst n
      exact (twelve c no small).2 free
    exact (longer c (by omega) gap (by omega)).2 small
  have big : 21 ≤ A.card := by omega
  by_contra! he
  have hd := peel_min_degree big hi ih he
  have order : 2*d A.card + 1 ≤ A.card := by unfold d; split_ifs <;> omega
  have h8 : d A.card = 8 → A.card ≤ 24 := by unfold d; split_ifs <;> omega
  have odd := vo A big hi hc bp _ (d_range _ big hi).1 order h8 hd
  exact he.not_ge (late A big hi no odd hd ih)

end C11Extremal
