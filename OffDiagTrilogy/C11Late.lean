module

public import OffDiagTrilogy.C11Arithmetic
public import OffDiagTrilogy.C11TestSets
public import OffDiagTrilogy.C11Cert

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal
open Local
set_option maxHeartbeats 2000000

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}
set_option linter.unusedSectionVars false

/-- Minimise among odd lengths at least eleven. No degree-dependent lower
bound on the resulting minimum is used. -/
theorem shortest_odd (hn : ¬ HasC G S 11) (long : LongOdd G S) :
    ∃ n, 13 ≤ n ∧ n % 2 = 1 ∧ HasC G S n ∧ Shorter G S n := by
  classical
  let P (n : ℕ) := 11 ≤ n ∧ Odd n ∧ HasC G S n
  have h : ∃ n, P n := long
  obtain ⟨lo,odd,c⟩ := Nat.find_spec h
  have ho := Nat.odd_iff.mp odd
  have ne : Nat.find h ≠ 11 := fun he => hn (he ▸ c)
  exact ⟨_,by omega,ho,c,fun k hk lt ok ck =>
    Nat.find_min h lt ⟨hk,Nat.odd_iff.mpr ok,ck⟩⟩

/-- Incidence inequalities (4) and (5). The term h is the number of
internal edges in excess of the n edges of the rim. -/
theorem incidences (c : Cyc G S f) (lo : 13 ≤ n)
    (md : ∀ v ∈ S, d S.card ≤ deg G S v)
    (ih : ∀ T ⊆ S, T.card < S.card → edges G T ≤ M T.card)
    (he : M S.card < edges G S) :
    let U := S \ verts f
    let X := crossEdges G U (verts f)
    let h := edges G (verts f) - n
    (d S.card - 2)*n ≤ 2*h+X ∧ M S.card + 1 ≤ n + h + X + M (S.card - n) := by
  intro U X h
  have un : verts f ∪ U = S := union_sdiff_of_subset c.sub
  have cu : U.card = S.card - n := by unfold U; rw [card_sdiff_of_subset c.sub,vc c.inj]
  have prev := ih U sdiff_subset (by have := c.le; omega)
  rw [cu] at prev
  have lb : (verts f).card * d S.card ≤ crossEdges G (verts f) S := by
    rw [crossEdges_eq_sum_deg]
    simpa using (sum_le_sum (fun v hv => md v (c.sub hv)) :
      ∑ _ ∈ verts f, d S.card ≤ ∑ v ∈ verts f, deg G S v)
  have hs := crossEdges_union_right G (S := verts f) (disjoint_sdiff : Disjoint (verts f) U)
  rw [un,crossEdges_comm G (verts f) U] at hs
  rw [hs,vc c.inj,show crossEdges G (verts f) (verts f) = 2*edges G (verts f) from
    (double G _).symm, mul_comm n] at lb
  have split := split_sub G c.sub
  rw [Nat.sub_mul]
  unfold h X U at *
  omega

theorem many_four (c : Cyc G S f) (bound : ∀ v ∈ S \ verts f, deg G (verts f) v ≤ 4)
    (lb : 14+3*(S.card-n) ≤ crossEdges G (S \ verts f) (verts f)) :
    14 ≤ ((S \ verts f).filter (fun x => deg G (verts f) x = 4)).card := by
  let U := S \ verts f
  let Q := U.filter (fun x => deg G (verts f) x = 4)
  have us : U.card = S.card - n := by unfold U; rw [card_sdiff_of_subset c.sub,vc c.inj]
  have qs : Q ⊆ U := filter_subset _ _
  have ub := cut_bound G (A := Q) (fun x hx => bound x (qs hx))
  have low : crossEdges G (U \ Q) (verts f) ≤ (U \ Q).card * 3 := by
    apply cut_bound
    intro x hx
    obtain ⟨hx,hq⟩ := mem_sdiff.mp hx
    have ne : deg G (verts f) x ≠ 4 := fun he => hq (mem_filter.mpr ⟨hx,he⟩)
    have := bound x hx
    omega
  rw [card_sdiff_of_subset qs] at low
  have e := crossEdges_union_left G (T := verts f) (disjoint_sdiff : Disjoint Q (U \ Q))
  rw [union_sdiff_of_subset qs] at e
  have := card_le_card qs
  change 14+3*(S.card-n) ≤ crossEdges G U (verts f) at lb
  change 14 ≤ Q.card
  omega

theorem final_obstruction {f : Fin 13 → V} (c : Cyc G S f) (no : Shorter G S 13)
    (lo : 34 ≤ S.card) (hi : S.card ≤ 41)
    (md : ∀ v ∈ S, d S.card ≤ deg G S v)
    (bound : ∀ v ∈ S \ verts f, deg G (verts f) v ≤ 4)
    (lb : need S.card 13 ≤ crossEdges G (S \ verts f) (verts f)) : False := by
  obtain ⟨many,k₂,k₅⟩ := final_pass _ lo hi
  have q := many_four c bound (many.trans lb)
  obtain ⟨g,cg,vg,t,ht,L,len,cp⟩ :=
    three_copies c no (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) q
  have e := test_inequality cg no ht len cp _ md
  dsimp only at e
  rw [vg,card_sdiff_of_subset c.sub,vc c.inj] at e
  have := d_range S.card (by omega) hi
  omega

theorem late_bound (G : Graph) [DecidableRel G.Adj] : Late G := by
  intro S lt ht hn long md ih
  by_contra! he
  obtain ⟨n,lo,odd,⟨f,c⟩,no⟩ := shortest_odd hn long
  have nt := c.le
  have hi := nt.trans ht
  let U := S \ verts f
  let X := crossEdges G U (verts f)
  have us : U.card = S.card - n := by unfold U; rw [card_sdiff_of_subset c.sub,vc c.inj]
  have edges := shortOdd_edges c lo hi odd no
  have degb (v) (hv : v ∈ U) := shortOdd_deg c lo hi odd no hv
  have ub : X ≤ (S.card-n)*exteriorCap n := by rw [← us]; exact cut_bound G degb
  have lb : need S.card n ≤ X := by
    have inc := incidences c lo md ih he
    dsimp only at inc
    unfold need X U
    omega
  have h := (first_pass _ _ lt ht lo nt odd).mp (lb.trans ub)
  have small : n = 13 ∨ n = 15 := by omega
  obtain ⟨high,pass⟩ := second_pass _ _ lt ht small
  have bound (x) (hx : x ∈ U) : deg G (verts f) x ≤ 4 := by
    by_contra! big
    have first := degb x hx
    have cap : exteriorCap n = 6 := by simp [exteriorCap,show n ≤ 15 by omega]
    have rest : crossEdges G (U.erase x) (verts f) ≤ (U.erase x).card * 2 := by
      apply cut_bound
      intro y hy
      exact large_masks small c no hx big (mem_erase.mp hy).2 (mem_erase.mp hy).1
    rw [card_erase_of_mem hx] at rest
    have e := crossEdges_union_left G (T := verts f)
      (disjoint_singleton_left.mpr (notMem_erase x U))
    rw [singleton_union, insert_erase hx, crossEdges_eq_sum_deg G {x},sum_singleton] at e
    change X = deg G (verts f) x + crossEdges G (U.erase x) (verts f) at e
    have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
    omega
  have cu : X ≤ U.card * 4 := cut_bound G bound
  obtain ⟨rfl,low⟩ := pass.mp (by omega)
  exact final_obstruction c no low ht md bound lb

end C11Extremal
