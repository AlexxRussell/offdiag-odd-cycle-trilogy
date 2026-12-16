module

public import OffDiagTrilogy.ABBase

@[expose] public section

open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {Q Y C D : Finset V} {k m t l : ℕ}

private lemma clique_meets_indep (cl : IsCliqueSet G Q) (ind : IsIndep G C) :
    (Q ∩ C).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hxq,hxc⟩ := mem_inter.mp hx
  obtain ⟨hyq,hyc⟩ := mem_inter.mp hy
  by_contra ne
  exact ind x hxc y hyc (cl x hxq y hyq ne)

/-- Away from the star center, every crossing edge is red. The side opposite
the remaining clique therefore supplies all the required rows. -/
private lemma opposite_rows (c : Palette R B G k m t l) (qy : Disjoint Q Y)
    (blue : IsIndep B (Q ∪ Y)) (ds : Disjoint C D) (parts : C ∪ D = Q ∪ Y)
    (ind : IsIndep R D) (nc : C.card ≤ 2*k) (s : V) (sub : Q.erase s ⊆ C)
    (star : ∀ a ∈ C, ∀ x ∈ D, G.Adj a x → a = s ∨ x = s) :
    ∃ Z ⊆ Y, Q.card + Y.card ≤ Z.card + 2*k + 1 ∧ IsIndep R Z ∧
      ∀ z ∈ Z, Q.card ≤ (Q.filter (R.Adj z)).card + 1 := by
  have rows : D.erase s ⊆ Y := by
    intro z hz
    obtain ⟨ne,hd⟩ := mem_erase.mp hz
    have hm : z ∈ Q ∪ Y := by rw [← parts]; exact mem_union_right _ hd
    exact (mem_union.mp hm).resolve_left fun hq =>
      disjoint_left.mp ds (sub (mem_erase.mpr ⟨ne,hq⟩)) hd
  refine ⟨D.erase s,rows,?_,ind.mono (erase_subset _ _),?_⟩
  · have total := congrArg Finset.card parts
    rw [card_union_of_disjoint ds,card_union_of_disjoint qy] at total
    have loss : D.card - 1 ≤ (D.erase s).card := pred_card_le_card_erase
    omega
  · intro z hz
    obtain ⟨zs,zd⟩ := mem_erase.mp hz
    have neighbors : Q.erase s ⊆ Q.filter (R.Adj z) := by
      intro a ha
      have ac := sub ha
      obtain ⟨as',aq⟩ := mem_erase.mp ha
      exact mem_filter.mpr ⟨aq,c.red (apart ds.symm zd ac)
        (blue z (mem_union_right _ (rows hz)) a (mem_union_left _ aq))
        (fun e => (star a ac z zd e.symm).elim as' zs)⟩
    exact Nat.sub_le_iff_le_add.mp (pred_card_le_card_erase.trans (card_le_card neighbors))

/-- Apply two-color stability on the blue-independent set. A green triangle
rules out green bipartiteness, and deleting the star center leaves the rest
of the green clique in a single part. -/
theorem stability_rows (hk : 3 ≤ k) (c : Palette R B G k m t l) (qy : Disjoint Q Y)
    (cl : IsCliqueSet G Q) (blue : IsIndep B (Q ∪ Y)) (nq : 3 ≤ Q.card)
    (big : 3*k + 1 ≤ Q.card + Y.card) :
    ∃ Z ⊆ Y, Q.card + Y.card ≤ Z.card + 2*k + 1 ∧ IsIndep R Z ∧
      ∀ z ∈ Z, Q.card ≤ (Q.filter (R.Adj z)).card + 1 := by
  have size : 3*k + 1 ≤ (Q ∪ Y).card := by rwa [card_union_of_disjoint qy]
  obtain ⟨C,D,ds,parts,le,nc,lay⟩ := OffDiagOdd.Bridge.stability_on hk size c.redLength c.noR c.noG
    (fun x hx y hy ne => (c.cover x y ne).imp_right
      (fun e => e.resolve_left (blue x hx y hy))) c.rg
  have cover : Q ⊆ C ∪ D := by rw [parts]; exact subset_union_left
  rcases lay with lay | ⟨_,lay⟩
  · obtain ⟨s,_,star⟩ := lay.star
    by_cases sub : Q.erase s ⊆ C
    · exact opposite_rows c qy blue ds parts lay.iq nc s sub star
    have sub' : Q.erase s ⊆ D := by
      obtain ⟨a,ha,hac⟩ := not_subset.mp sub
      obtain ⟨as',aq⟩ := mem_erase.mp ha
      have ad := (mem_union.mp (cover aq)).resolve_left hac
      intro x hx
      obtain ⟨xs,xq⟩ := mem_erase.mp hx
      refine (mem_union.mp (cover xq)).resolve_left fun xc => ?_
      exact (star x xc a ad (cl x xq a aq (apart ds xc ad))).elim xs as'
    exact opposite_rows c qy blue ds.symm (by rw [union_comm,parts]) lay.ip (le.trans nc) s sub'
      (fun x hx y hy e => (star y hy x hx e.symm).symm)
  · have bound := card_union_le (Q ∩ C) (Q ∩ D)
    rw [← inter_union_distrib_left,inter_eq_left.mpr cover] at bound
    have := clique_meets_indep cl lay.ip
    have := clique_meets_indep cl lay.iq
    omega

end OffDiagOdd.Bridge
