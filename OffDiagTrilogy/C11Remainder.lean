module

public import OffDiagTrilogy.C11Arithmetic
public import OffDiagTrilogy.C11DenseGeometry

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal

variable {G : Graph} [DecidableRel G.Adj] {Z A B : VS}

def SeedPaths (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ A B : VS, DenseSeed G A B → CorePaths G A B 2

def SmallRemainder (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ T : VS, 13 ≤ T.card → T.card ≤ 24 → edges G T ≤ F0 T.card

def SparseRemainder (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ T : VS, 25 ≤ T.card → T.card ≤ 29 → SeedFree G T → edges G T ≤ M T.card

/-- Within Z, the vertices with two or more neighbours in the second seed
are also included by the first expansion of that seed in the full graph. -/
theorem secondary_cut (hno : ¬ cycleGraph 11 ⊑ G) (hpaths : SeedPaths G)
    (s : DenseSeed G A B) (hmax : firstExpCard G A B + Z.card ≤ 41)
    (sub : A ∪ B ⊆ Z) :
    crossEdges G (Z \ (A ∪ B)) (A ∪ B) ≤ (Z.card - 12) + 5*(29-Z.card) := by
  let X := univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ deg G A v)
  let Y := univ.filter (fun v => v ∉ A ∧ v ∉ B ∧ 2 ≤ deg G B v)
  let U := Z \ (A ∪ B)
  let K := U.filter (fun v => 2 ≤ deg G (A ∪ B) v)
  have hc := hpaths _ _ s
  obtain ⟨dis,ca,cb,_⟩ := s
  have card : (A ∪ B).card = 12 := by rw [card_union_of_disjoint dis,ca,cb]
  have sep (v : V) (hv : v ∈ U) : deg G A v = 0 ∨ deg G B v = 0 := by
    have nh := (mem_sdiff.mp hv).2
    simp only [mem_union, not_or] at nh
    by_contra! h
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
    exact expand_core_separation hno (by decide) hc nh.1 nh.2
      (mem_filter.mp ha).1 (mem_filter.mp hb).1 ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  have dAY : Disjoint A Y := disjoint_left.mpr fun _ ha hy => (mem_filter.mp hy).2.1 ha
  have dBX : Disjoint B X := disjoint_left.mpr fun _ hb hx => (mem_filter.mp hx).2.2.1 hb
  change (A ∪ Y).card + (B ∪ X).card + Z.card ≤ 41 at hmax
  rw [card_union_of_disjoint dAY, card_union_of_disjoint dBX, ca, cb] at hmax
  have ks : K ⊆ X ∪ Y := by
    intro v hv
    obtain ⟨hu,hh⟩ := mem_filter.mp hv
    have nh := (mem_sdiff.mp hu).2
    simp only [mem_union, not_or] at nh
    rw [deg_union G dis] at hh
    rcases sep v hu with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,nh.1,nh.2,by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,nh.1,nh.2,by omega⟩)
  have kc := (card_le_card ks).trans (card_union_le _ _)
  have h6 : crossEdges G K (A ∪ B) ≤ K.card * 6 := by
    apply cut_bound
    intro v hv
    have ha := deg_le G A v
    have hb := deg_le G B v
    have := sep v (mem_filter.mp hv).1
    rw [deg_union G dis]
    omega
  have h1 : crossEdges G (U \ K) (A ∪ B) ≤ (U \ K).card * 1 := by
    apply cut_bound
    intro v hv
    have hn := (mem_sdiff.mp hv).2
    simp only [K, mem_filter, (mem_sdiff.mp hv).1,true_and] at hn
    omega
  have ku : K ⊆ U := filter_subset _ _
  have e := crossEdges_union_left G (T := A ∪ B) (disjoint_sdiff : Disjoint K (U \ K))
  rw [union_sdiff_of_subset ku] at e
  have cu : U.card = Z.card-12 := by unfold U; rw [card_sdiff_of_subset sub,card]
  have := card_le_card ku
  rw [card_sdiff_of_subset ku] at h1
  change crossEdges G U (A ∪ B) ≤ _
  omega

theorem secondary_bound (hno : ¬ cycleGraph 11 ⊑ G) (hpaths : SeedPaths G)
    (small : SmallRemainder G) (lo : 25 ≤ Z.card) (hi : Z.card ≤ 29)
    (s : DenseSeed G A B) (hmax : firstExpCard G A B + Z.card ≤ 41)
    (sub : A ∪ B ⊆ Z) : edges G Z ≤ secondary Z.card := by
  have cut := secondary_cut hno hpaths s hmax sub
  obtain ⟨dis,ca,cb,ia,ib,_⟩ := s
  have inner : edges G (A ∪ B) ≤ 36 := by
    rw [split_edges G dis, no_edges G ia, no_edges G ib,zero_add,zero_add]
    simpa [ca,cb] using crossEdges_le_card_mul_card G A B
  have card : (Z \ (A ∪ B)).card = Z.card - 12 := by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,ca,cb]
  have rest := small (Z \ (A ∪ B)) (by omega) (by omega)
  rw [card] at rest
  rw [split_sub G sub, secondary]
  omega

theorem remainder_bound (hno : ¬ cycleGraph 11 ⊑ G) (hpaths : SeedPaths G)
    (small : SmallRemainder G) (sparse : SparseRemainder G)
    (lo : 13 ≤ Z.card) (hi : Z.card ≤ 29)
    (hm : ∀ A B, DenseSeed G A B → firstExpCard G A B + Z.card ≤ 41) :
    edges G Z ≤ F0 Z.card := by
  by_cases h : Z.card ≤ 24
  · exact small Z lo h
  by_cases hs : SeedFree G Z
  · simpa [F0,h,show ¬ Z.card ≤ 19 by omega] using sparse Z (by omega) hi hs
  unfold SeedFree at hs
  push Not at hs
  obtain ⟨A,ha,B,hb,s⟩ := hs
  exact (secondary_bound hno hpaths small (by omega) hi s (hm A B s) (union_subset ha hb)).trans
    (secondary_le _ (by omega) hi)

theorem dense_of_paths_remainders (hno : ¬ cycleGraph 11 ⊑ G)
    (halpha : ∀ I : VS, Ind G I → I.card ≤ 15) (hs : ∃ A B : VS, DenseSeed G A B)
    (hpaths : SeedPaths G) (small : SmallRemainder G) (sparse : SparseRemainder G) :
    G.edgeFinset.card ≤ 260 := by
  obtain ⟨a,b,x,y,Z,hb,ba,_,_,_,_,_,lo,hi,total,hm,edge⟩ :=
    dense_geometry hno halpha hpaths hs
  have hz := remainder_bound hno hpaths small sparse lo hi fun A B s => by
    have := hm A B s
    omega
  have := dense_arithmetic a b x y Z.card hb ba lo hi total
  omega

end C11Extremal
