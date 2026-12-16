module

public import OffDiagTrilogy.C11CertMasks

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal
open Cert

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

private def degrees (n : ℕ) : Bool :=
  explore (allow n) (fun t => t.length ≤ exteriorCap n) [] (List.range n)

private theorem degrees_all {n : ℕ} (lo : 13 ≤ n) (hi : n ≤ 41) (odd : n % 2 = 1) :
    degrees n = true := by
  obtain ⟨k,hk,he⟩ : ∃ k, k ≤ 14 ∧ n = 2 * k + 13 := ⟨(n-13)/2,by omega,by omega⟩
  subst n
  interval_cases k <;> decide +kernel

theorem shortOdd_deg {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V} {x : V}
    (c : Cyc G S f) (lo : 13 ≤ n) (hi : n ≤ 41) (odd : n % 2 = 1)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k)
    (hx : x ∈ S \ verts f) : deg G (verts f) x ≤ exteriorCap n := by
  obtain ⟨T,hd,he,h⟩ := explore_mask c hx no (degrees_all lo hi odd)
  rw [← mask_card c x, ← he, List.toFinset_card_of_nodup hd]
  exact of_decide_eq_true h

theorem exterior_bound (G : Graph) [DecidableRel G.Adj] : ExteriorBound G :=
  fun c lo hi odd no hx => shortOdd_deg c lo hi odd no hx

end C11Extremal
