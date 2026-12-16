module

public import OffDiagTrilogy.C11BrandtTriangle

@[expose] public section

/-!
# The cut and the exterior of a twelve-cycle

Peel any exterior vertex whose cost is at most b plus half the exterior order.
If none exists, each exterior neighbourhood has more than half the exterior.
Every exterior vertex then lies in a triangle. Each vertex of such a triangle
meets the cycle at least three times, so the triangle bound gives equality.
-/

open Finset
namespace C11Extremal.Brandt
set_option maxHeartbeats 1200000
variable {G : Graph} [DecidableRel G.Adj] {S U : VS} {f : Fin 12 → V}

private lemma dense_exterior {b : ℕ}
    (c : Cyc G S f) (no : ¬ HasC G S 11)
    (sub : U ⊆ S \ verts f) (size : U.card ≤ 8)
    (lb : 5 ≤ b) (cap : ∀ x ∈ U, deg G (verts f) x ≤ b)
    (high : ∀ x ∈ U, b + U.card / 2 < deg G U x + deg G (verts f) x) :
    edges G U + crossEdges G U (verts f) ≤ U.card*b + U.card*U.card/4 := by
  have large (x) (hx : x ∈ U) : U.card < 2*deg G U x := by
    have := high x hx
    have := cap x hx
    omega
  have three (x) (hx : x ∈ U) : 3 ≤ deg G (verts f) x := by
    have hd : deg G U x ≤ U.card - 1 := by
      rw [← card_erase_of_mem hx]
      exact card_le_card fun y hy =>
        mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have := high x hx
    omega
  have upper (x) (hx : x ∈ U) : deg G (verts f) x ≤ 3 := by
    have dx := large x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U.filter (G.Adj x)).card by
      change 0 < deg G U x
      omega)
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    have dy := large y hy
    let X := U.filter (G.Adj x)
    let Y := U.filter (G.Adj y)
    have hxy : (X ∪ Y).card ≤ U.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have de : (X ∪ Y).card + (X ∩ Y).card = deg G U x + deg G U y :=
      card_union_add_card_inter _ _
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
    obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
    obtain ⟨hz,xz⟩ := mem_filter.mp hzx
    have := triangle_bound c no (sub hx) (sub hy) (sub hz) xy (mem_filter.mp hzy).2 xz.symm
    have := three y hy
    have := three z hz
    omega
  have hcut := cut_bound G upper
  have he := complete_bound G U
  have hb := Nat.mul_le_mul_left U.card lb
  have num : ∀ m : Fin 9, m.val*(m.val-1)/2 + m.val*3 ≤ m.val*5 + m.val*m.val/4 := by decide
  have num' := num ⟨U.card,by omega⟩
  dsimp at num'
  omega

theorem weighted_exterior {b : ℕ}
    (c : Cyc G S f) (no : ¬ HasC G S 11)
    (sub : U ⊆ S \ verts f) (size : U.card ≤ 8)
    (lb : 5 ≤ b) (cap : ∀ x ∈ U, deg G (verts f) x ≤ b) :
    edges G U + crossEdges G U (verts f) ≤ U.card*b + U.card*U.card/4 := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rw [← hn]
    by_cases high : ∀ x ∈ U, b + U.card / 2 < deg G U x + deg G (verts f) x
    · exact dense_exterior c no sub size lb cap high
    push Not at high
    obtain ⟨x,hx,le⟩ := high
    have drop := erase_subset x U
    have eq := card_erase_of_mem hx
    have positive := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
    have prev := ih _ (show (U.erase x).card < n by omega) (drop.trans sub)
      (by omega) (fun y hy => cap y (drop hy)) rfl
    have cross : crossEdges G U (verts f) =
        deg G (verts f) x + crossEdges G (U.erase x) (verts f) := by
      rw [crossEdges_eq_sum_deg,crossEdges_eq_sum_deg,← add_sum_erase _ _ hx]
    have num : ∀ m : Fin 9, (m.val-1)*(m.val-1)/4 + m.val/2 = m.val*m.val/4 := by decide
    have num' := num ⟨U.card,by omega⟩
    dsimp at num'
    have prod : (U.erase x).card * b + b = U.card*b := by
      rw [← Nat.succ_mul, eq, show (U.card - 1).succ = U.card by omega]
    have := erase_edges G hx
    rw [eq] at prev prod
    omega

end C11Extremal.Brandt
