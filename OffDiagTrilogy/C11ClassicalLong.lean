module

public import OffDiagTrilogy.C11BrandtCycles
public import OffDiagTrilogy.C11CertBase

@[expose] public section

/-! Base-order extremal estimates for a shortest cycle of length ≥ 11
when the shortest such cycle has at least thirteen vertices. -/
open SimpleGraph Finset
namespace C11Extremal.Brandt
set_option maxHeartbeats 2000000

private def rimBound (n : ℕ) : ℕ :=
  if n = 13 then 25 else n * (2 + (19 - n)) / 2

private def attachBound (n : ℕ) : ℕ :=
  if n = 14 then 4 else n / 2

private theorem small_long_table (n t : ℕ) (lo : 13 ≤ n) (nt : n ≤ t) (hi : t ≤ 24) :
    4 * rimBound n ≤ n*n ∧ (t ≤ 20 →
    rimBound n + (t - n) * attachBound n + (t - n) * (t - n - 1) / 2 ≤ M t) := by
  have check : ∀ i j : Fin 25, 13 ≤ i.val → i.val ≤ j.val →
      4 * rimBound i.val ≤ i.val*i.val ∧ (j.val ≤ 20 →
      rimBound i.val + (j.val - i.val) * attachBound i.val +
      (j.val - i.val) * (j.val - i.val - 1) / 2 ≤ M j.val) := by decide +kernel
  exact check ⟨n,by omega⟩ ⟨t,by omega⟩ lo nt

theorem long_bound {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}
    (c : Cyc G S f) (lo : 13 ≤ n) (gap : Gap G S n)
    (hi : S.card ≤ 24) (ch : ChordBound G) :
    (4 * edges G (verts f) ≤ n*n) ∧ (S.card ≤ 20 → edges G S ≤ M S.card) := by
  obtain ⟨r,t⟩ := small_long_table _ _ lo c.le hi
  have rim : edges G (verts f) ≤ rimBound n := by
    by_cases short : n = 13
    · subst n
      exact ch c lo (by decide) (by decide) fun k hk lt _ => gap k hk lt
    have dd (v : V) (hv : v ∈ verts f) : deg G (verts f) v ≤ 2 + (19 - n) := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact cycle_deg c (by omega) gap _
    have b : orderedEdgesIn G (verts f) ≤ (verts f).card * (2 + (19 - n)) :=
      cut_bound G dd
    rw [← double, vc c.inj] at b
    rw [rimBound, if_neg short]
    omega
  refine ⟨(Nat.mul_le_mul_left _ rim).trans r,fun small => ?_⟩
  let U := S \ verts f
  have out (x : V) (hx : x ∈ U) : deg G (verts f) x ≤ attachBound n := by
    unfold attachBound
    split
    · subst n
      exact cut_four c gap hx
    exact cut_half c (by omega) gap hx
  have b := cut_bound G out
  have cb := complete_bound G U
  have sz : U.card = S.card - n := by unfold U; rw [card_sdiff_of_subset c.sub,vc c.inj]
  rw [sz] at b cb
  have e : edges G S = edges G (verts f) + edges G U + crossEdges G U (verts f) :=
    split_sub G c.sub
  have := t small
  omega

end C11Extremal.Brandt
