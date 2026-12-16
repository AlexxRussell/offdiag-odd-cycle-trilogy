module

public import OffDiagTrilogy.C11CertExterior
public import OffDiagTrilogy.C11CertRotate
public import OffDiagTrilogy.C11CertData13
public import OffDiagTrilogy.C11CertData15
public import OffDiagTrilogy.C11CertData17
public import OffDiagTrilogy.C11CertData19
public import OffDiagTrilogy.C11CertData21
public import OffDiagTrilogy.C11CertData23
public import OffDiagTrilogy.C11CertData25
public import OffDiagTrilogy.C11CertData27
public import OffDiagTrilogy.C11CertData29
public import OffDiagTrilogy.C11CertData31
public import OffDiagTrilogy.C11CertData33
public import OffDiagTrilogy.C11CertData35
public import OffDiagTrilogy.C11CertData37
public import OffDiagTrilogy.C11CertData39
public import OffDiagTrilogy.C11CertData41

@[expose] public section

/-! Local chord and exterior degree bounds on shortest long odd cycles. -/
open SimpleGraph Finset
namespace C11Extremal
open Cert

theorem all_covered (n : ℕ) (lo : 13 ≤ n) (hi : n ≤ 41) (odd : n % 2 = 1) :
    ∀ d ∈ [2,4,6,8], Covered n d := by
  obtain ⟨k,hk,he⟩ : ∃ k, k ≤ 14 ∧ n = 2 * k + 13 := ⟨(n-13)/2,by omega,by omega⟩
  subst n
  interval_cases k
  · exact covered13
  · exact covered15
  · exact covered17
  · exact covered19
  · exact covered21
  · exact covered23
  · exact covered25
  · exact covered27
  · exact covered29
  · exact covered31
  · exact covered33
  · exact covered35
  · exact covered37
  · exact covered39
  · exact covered41

theorem chord_bound (G : Graph) [DecidableRel G.Adj] : ChordBound G :=
  chord_bound_of_covered all_covered G

theorem shortOdd_edges {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}
    (c : Cyc G S f) (lo : 13 ≤ n) (hi : n ≤ 41) (odd : n % 2 = 1)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k) :
    edges G (verts f) ≤ n + chordCap n :=
  chord_bound G c lo hi odd no

end C11Extremal
