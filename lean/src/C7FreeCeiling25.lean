import C7Local

/-!
# Edge count on 25 vertices

An independent neighborhood of order nine gives the bound directly.
Otherwise every vertex outside the triangles contributes at most eight
to the degree sum. A clique of order at least three closed under
triangles also contributes at most eight per vertex on average.

The block reduction isolates the remaining degree sum on vertices in
triangle components that are not cliques. The unconditional theorem uses
a second counting argument, summing a local inequality over all roots.
-/

namespace OffDiagOdd
open SimpleGraph Finset

namespace C7

variable {G : Graph} [DecidableRel G.Adj]

/-- Vertices whose neighborhoods contain an edge. -/
noncomputable def onTri (G : Graph) [DecidableRel G.Adj] : VS := by
  classical
  exact univ.filter fun x => ¬ Indep G (N G x)

lemma onTri_iff {x : V} : x ∈ onTri G ↔ ¬ Indep G (N G x) := by
  classical
  simp [onTri]

theorem of_triangle_sum (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G)
    (bound : cut G (onTri G) univ ≤ 8 * (onTri G).card + 9) :
    G.edgeFinset.card ≤ 104 := by
  let T := onTri G
  by_cases full : ∃ v, Star G v
  · obtain ⟨v,sv⟩ := full
    exact (star_ceiling hn hα sv).trans (by decide)
  have other : cut G (univ \ T) univ ≤ (univ \ T).card * 8 := by
    apply cut_le
    intro v hv
    have hi : Indep G (N G v) :=
      not_not.mp fun h => (mem_sdiff.mp hv).2 (onTri_iff.mpr h)
    have cap := hα _ hi
    by_contra! big
    exact full ⟨v,le_antisymm cap big,hi⟩
  have split := cut_add G (disjoint_sdiff : Disjoint T (univ \ T)) univ
  rw [union_sdiff_of_subset (subset_univ T),cut_all] at split
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at other
  have ct : T.card ≤ 25 := by simpa using (card_le_univ T)
  change cut G T univ ≤ 8 * T.card + 9 at bound
  omega

/-- All triangles meeting a block lie entirely inside it. -/
lemma Block.contains {C : VS} (h : Block G C) {x y z : V} (hx : x ∈ C)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : y ∈ C := by
  by_contra out
  have p := h.closed _ hx _ (inN.mpr xy) out
  exact (plain_mem.mp p).2 _ (inN.mpr xz) yz

lemma Block.partner {C : VS} (h : Block G C) {x y : V} (hx : x ∈ C) (hy : y ∈ C)
    (ne : x ≠ y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨z,hz,ho⟩ := other_vertex (show ({x,y} : VS).card < C.card by
    rw [card_pair ne]; exact h.size)
  simp only [mem_insert,mem_singleton,not_or] at ho
  exact ⟨z,h.clique _ hx _ hz (Ne.symm ho.1),h.clique _ hy _ hz (Ne.symm ho.2)⟩

lemma Block.sub_of_meet {C D : VS} (h : Block G C) (k : Block G D)
    {x : V} (hx : x ∈ C) (hy : x ∈ D) : C ⊆ D := by
  intro y yc
  by_cases e : x = y
  · exact e ▸ hy
  obtain ⟨z,xz,yz⟩ := h.partner hx yc e
  exact k.contains hy (h.clique _ hx _ yc e) xz yz

lemma Block.tri {C : VS} (h : Block G C) : C ⊆ onTri G := by
  intro x hx
  obtain ⟨y,hy,n⟩ := other_vertex (show ({x} : VS).card < C.card by
    rw [card_singleton]; have := h.size; omega)
  have ne : x ≠ y := fun e => n (mem_singleton.mpr e.symm)
  obtain ⟨z,xz,yz⟩ := h.partner hx hy ne
  exact onTri_iff.mpr fun hi =>
    hi _ (inN.mpr (h.clique _ hx _ hy ne)) _ (inN.mpr xz) yz

theorem sum_blocks (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G) (S : VS)
    (cover : ∀ x ∈ S, ∃ C ⊆ S, x ∈ C ∧ Block G C) : cut G S univ ≤ 8 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp [cut]
    obtain ⟨x,hx⟩ := ne
    obtain ⟨C,cs,xc,h⟩ := cover x hx
    have small : S \ C ⊂ S := ⟨sdiff_subset,fun t => (mem_sdiff.mp (t hx)).2 xc⟩
    have rest := ih _ small (by
      intro y hy
      obtain ⟨ys,yc⟩ := mem_sdiff.mp hy
      obtain ⟨D,ds,yd,k⟩ := cover y ys
      exact ⟨D,fun z zd => mem_sdiff.mpr ⟨ds zd,fun zc =>
        yc (k.sub_of_meet h zd zc yd)⟩,yd,k⟩)
    have now := block_sum hn hα h
    have add := cut_add G (disjoint_sdiff : Disjoint C (S \ C)) univ
    rw [union_sdiff_of_subset cs] at add
    have c := card_sdiff_add_card_eq_card cs
    omega

/-- Vertices of triangles that belong to no clique closed under triangles. -/
noncomputable def residual (G : Graph) [DecidableRel G.Adj] : VS := by
  classical
  exact (onTri G).filter fun x => ¬ ∃ C, x ∈ C ∧ Block G C

theorem of_residual (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G)
    (bound : cut G (residual G) univ ≤ 8 * (residual G).card + 9) :
    G.edgeFinset.card ≤ 104 := by
  classical
  apply of_triangle_sum hn hα
  let S := residual G
  have sub : S ⊆ onTri G := filter_subset _ _
  have covered := sum_blocks hn hα (onTri G \ S) (by
    intro x hx
    obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
    have ex : ∃ C, x ∈ C ∧ Block G C :=
      not_not.mp fun n => xs (mem_filter.mpr ⟨xt,n⟩)
    obtain ⟨C,xc,h⟩ := ex
    exact ⟨C,fun y hy => mem_sdiff.mpr ⟨h.tri hy,fun ys =>
      (mem_filter.mp ys).2 ⟨C,hy,h⟩⟩,xc,h⟩)
  have eq := cut_add G (disjoint_sdiff : Disjoint S (onTri G \ S)) univ
  rw [union_sdiff_of_subset sub] at eq
  have := card_sdiff_add_card_eq_card sub
  change cut G S univ ≤ 8 * S.card + 9 at bound
  omega

end C7

/-- The ceiling when the edges in triangles form vertex-disjoint cliques. -/
theorem c7_free_edge_le_104_of_blocks
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9)
    (cover : ∀ x ∈ C7.onTri G, ∃ C, x ∈ C ∧ C7.Block G C) :
    G.edgeFinset.card ≤ 104 := by
  apply C7.of_triangle_sum hno halpha
  refine le_trans (C7.sum_blocks hno halpha _ ?_) (Nat.le_add_right _ _)
  intro x hx
  obtain ⟨C,xc,h⟩ := cover x hx
  exact ⟨C,h.tri,xc,h⟩

/-- A necessary condition for a counterexample, with all clique components removed. -/
theorem c7_dense_residual
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9)
    (dense : 105 ≤ G.edgeFinset.card) :
    (∀ v, ¬ C7.Star G v) ∧
    8 * (C7.residual G).card + 10 ≤ C7.cut G (C7.residual G) univ := by
  constructor
  · intro v sv
    have := C7.star_ceiling hno halpha sv
    omega
  · by_contra! h
    have := C7.of_residual hno halpha (by omega)
    omega

open C7

/-- Outside the degree-nine star case, the neighbor degree sum admits a
quadratic bound whose square term will cancel in the global sum. -/
lemma C7.local_sum {G : C7.Graph} [DecidableRel G.Adj]
    (hn : ¬ cycleGraph 7 ⊑ G) (hα : C7.Alpha G) (v : C7.V) (no : ¬ C7.Star G v) :
    13 * (C7.N G v).card + C7.cut G (C7.N G v) univ ≤
      (C7.N G v).card * (C7.N G v).card + 109 := by
  let A := N G v
  let U := univ.erase v \ A
  let B := U.filter fun x => ∃ a ∈ A, G.Adj x a
  have bs : B ⊆ U := filter_subset _ _
  have root (a) (ha : a ∈ A) : G.Adj v a := inN.mp ha
  have s : A ⊆ univ.erase v := fun a ha => mem_erase.mpr ⟨(root _ ha).ne.symm,mem_univ _⟩
  have layer : Layer G v A B := by
    refine ⟨⟨hn,root,fun h => (mem_erase.mp (mem_sdiff.mp (bs h)).1).1 rfl,
      disjoint_sdiff.mono_right bs⟩,?_,fun _ h => (mem_filter.mp h).2⟩
    exact fun _ h e => (mem_sdiff.mp (bs h)).2 (inN.mpr e)
  have closed : ∀ z ∈ univ \ (A ∪ insert v B), ∀ a ∈ A, ¬ G.Adj z a := by
    intro z hz a ha za
    have out := (mem_sdiff.mp hz).2
    simp only [mem_union,mem_insert,not_or] at out
    exact out.2.2 (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨out.2.1,mem_univ _⟩,out.1⟩,a,ha,za⟩)
  have n := (split_vertex G v A U rfl rfl).1
  have t := layer.estimate hα closed rfl no (by have := card_le_card bs; omega)
  have z : cut G (U \ B) A = 0 := cut_zero G fun x hx a ha xa =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a,ha,xa⟩)
  have cross := cut_add G (disjoint_sdiff : Disjoint B (U \ B)) A
  rw [union_sdiff_of_subset bs,z,add_zero] at cross
  have first := cut_add G (show Disjoint {v} (univ.erase v) by simp) A
  have mid := cut_add G (disjoint_sdiff : Disjoint A U) A
  rw [show A ∪ U = univ.erase v from union_sdiff_of_subset s,cross] at mid
  have atRoot : cut G {v} A = A.card := by
    rw [cut,sum_singleton,deg,nb,filter_true_of_mem root]
  rw [show ({v} : C7.VS) ∪ univ.erase v = univ by simp,atRoot,mid,cut_comm G univ A] at first
  change 13*A.card + cut G A univ ≤ A.card*A.card + 109
  omega

lemma C7.neighbor_moment (G : C7.Graph) [DecidableRel G.Adj] :
    ∑ v, C7.cut G (C7.N G v) univ = ∑ v, (C7.N G v).card * (C7.N G v).card := by
  simp only [cut,N,nb,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have eq : (univ.filter fun v => G.Adj v u) = N G u := by
    ext v
    simp [adj_comm]
  rw [← sum_filter,sum_const,smul_eq_mul,eq]
  rfl

/-- A seven-cycle-free graph on 25 vertices with independence number at
most nine has at most 104 edges. -/
theorem c7_free_edge_le_104
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 7 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9) :
    G.edgeFinset.card ≤ 104 := by
  by_cases h : ∃ v, C7.Star G v
  · obtain ⟨v,hv⟩ := h
    exact (C7.star_ceiling hno halpha hv).trans (by decide)
  have t := sum_le_sum (s := univ) fun v _ => C7.local_sum hno halpha v (fun hv => h ⟨v,hv⟩)
  have all : ∑ v, (C7.N G v).card = 2 * G.edgeFinset.card := C7.cut_all G
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,all,C7.neighbor_moment,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  omega

#print axioms c7_free_edge_le_104
#print axioms C7.of_residual
#print axioms c7_dense_residual
#print axioms c7_free_edge_le_104_of_blocks
end OffDiagOdd
