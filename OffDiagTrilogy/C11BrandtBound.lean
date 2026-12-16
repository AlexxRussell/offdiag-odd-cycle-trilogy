module

public import OffDiagTrilogy.C11BrandtCycles
public import OffDiagTrilogy.C11BrandtWeight
public import OffDiagTrilogy.C11BrandtReplace
public import OffDiagTrilogy.C11BrandtFull
public import OffDiagTrilogy.C11ClassicalTwelve

@[expose] public section

/-!
# Small orders containing a twelve-cycle

A maximizing rim has at most 36 internal edges. If it spans at least 28
edges and the graph has no dense seed, every exterior vertex meets the
rim at most five times. Indeed a sixth attachment forces the full parity
pattern, and then replacing vertices proves the rim has all 36 edges.
-/

open Finset
namespace C11Extremal.Brandt

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {f : Fin 12 → V}

private lemma twelve_arith (r : ℕ) (hr : r ≤ 8) :
    36 + (r*6 + r*r/4) ≤ F0 (r+12) ∧
    27 + (r*6 + r*r/4) ≤ M (r+12) ∧
    35 + (r*5 + r*r/4) ≤ M (r+12) := by
  have h : ∀ i : Fin 9, 36 + (i.val*6 + i.val*i.val/4) ≤ F0 (i.val+12) ∧
      27 + (i.val*6 + i.val*i.val/4) ≤ M (i.val+12) ∧
      35 + (i.val*5 + i.val*i.val/4) ≤ M (i.val+12) := by decide
  exact h ⟨r,by omega⟩

theorem twelve_global (c : Cyc G S f) (no : ¬ HasC G S 11) (hi : S.card ≤ 20) :
    edges G S ≤ F0 S.card ∧ (SeedFree G S → edges G S ≤ M S.card) := by
  obtain ⟨g,cg,mx⟩ := max_rim c
  let U := S \ verts g
  have eq : U.card + 12 = S.card := by
    have h := card_sdiff_add_card_eq_card cg.sub
    rw [vc cg.inj] at h
    exact h
  have small : U.card ≤ 8 := by omega
  have gap : Gap G S 12 := by
    intro k lo hi
    have : k = 11 := by omega
    exact this.symm ▸ no
  have cap (x) (hx : x ∈ U) : deg G (verts g) x ≤ 6 :=
    cut_half cg le_rfl gap hx
  have split : edges G S = edges G (verts g) + edges G U + crossEdges G U (verts g) :=
    split_sub G cg.sub
  obtain ⟨inner,sparse⟩ := twelve_bound cg no
  have ext6 := weighted_exterior cg no (Subset.refl U) small (by decide : 5 ≤ 6) cap
  have num := twelve_arith U.card small
  rw [eq] at num
  refine ⟨by omega,fun hs => ?_⟩
  have tight := sparse hs
  by_cases big : 28 ≤ edges G (verts g)
  · have cap5 (x) (hx : x ∈ U) : deg G (verts g) x ≤ 5 := by
      by_contra! high
      have h6 : deg G (verts g) x = 6 := by have := cap x hx; omega
      obtain ⟨same,pattern⟩ := full_mask cg no big hx h6
      have := full_parity_dense cg mx hx h6 same pattern
      omega
    have ext5 := weighted_exterior cg no (Subset.refl U) small le_rfl cap5
    omega
  omega

end C11Extremal.Brandt
