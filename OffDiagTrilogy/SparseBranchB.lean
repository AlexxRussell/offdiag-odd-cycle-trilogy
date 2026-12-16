module

public import Mathlib
public import OffDiagTrilogy.SparseBranchB_Core
public import OffDiagTrilogy.SparseB_TableAndCores
public import OffDiagTrilogy.SparseB_Exceptional
public import OffDiagTrilogy.CertHypInstances

@[expose] public section

/-!
# Unconditional Stock Lean 4.33.1 Formalization of Piece 4 (`SparseBranchB`)
## Sparse Branch Closure: $e(R) \le 175$ under $C_9$-free, $\alpha(R) \le 12$, No Dense $5+5$ Seed

Combines all four verified Piece 4 components completely unconditionally:
1. `SparseBranchB_Core.olean`: Lemma 2 (short-circumference bounds), shortest long-cycle deletion,
   and $C_{10}$ external mask & maximality infrastructure.
2. `CertHypInstances.olean`: Unconditional discharge of all three certificate hypotheses:
   - `egHyp_inst : EGHyp` (`ErdosGallaiC9.olean`: Erdős–Gallai & Dirac for $C_{\ge 9}$),
   - `chordCertHyp_inst : ChordCertHyp` (`ChordTableCert` + `ChordTableBridge`: $C_{11}$–$C_{14}$),
   - `c10CertHyp_inst : C10CertHyp` (`C10CertCommon` + `C10CertPart0..4` + `C10CertAll` +
     `C10CertBridge` + `C10CertBridgeAE`: all `2,364` $C_9$-free $C_{10}$ graphs & Certs A–E).
3. `SparseB_TableAndCores.olean`: Remainder table $F_{\mathrm{sparse}}(11..23)$, no-$C_{10}$ $23$-vertex
   bound ($\le 91$), regular $C_{10}$ closure ($\le 175$), and $(4,6)$-core / three pure 4-masks closure ($\le 175$).
4. `SparseB_Exceptional.olean`: Exceptional $C_{10}$ external degree $\le 4$, $P_6$-free bound,
   Lemma 3 ($23$-vertex remainder $\le 97$ including bipartite $C_{12} \le 20$), and full Theorem 11.1 closure.

ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace R3C9BranchB

open SimpleGraph

private lemma Fsparse_eq_FsparseE (n : ℕ) : Fsparse n = FsparseE n := by
  unfold Fsparse FsparseE
  split <;> simp_all

/-- **Unconditional Piece 4 Master Theorem (`sparse_branchB_le_175`):**
    Every `C_9`-free graph `G` on `Fin 33` with independence number `α(G) ≤ 12` and
    no pair of disjoint independent `5`-sets with `≥ 22` cross-edges has at most `175` edges. -/
theorem sparse_branchB_le_175
    (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj]
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (halpha12 : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12)
    (hnoDense : ∀ A B : Finset (Fin 33), Disjoint A B → A.card = 5 → B.card = 5 →
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
      ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card < 22) :
    G.edgeFinset.card ≤ 175 := by
  have sp : Sparse G := ⟨hno9, halpha12, hnoDense⟩
  have tc : TableCoresHyp G := {
    no_c10_23 := fun S hcard hno10 => no_c10_card23_le_91 egHyp_inst chordCertHyp_inst sp hcard hno10
    f_bound := fun S hlo hhi => by
      rw [← Fsparse_eq_FsparseE]
      exact f_sparse_bound egHyp_inst chordCertHyp_inst c10CertHyp_inst sp hlo hhi
    reg_close := regular_c10_le_175 egHyp_inst chordCertHyp_inst c10CertHyp_inst sp
    pure4_close := three_pure_four_masks_le_175 egHyp_inst chordCertHyp_inst c10CertHyp_inst sp
  }
  exact sparse_branchB_of_hyps egHyp_inst chordCertHyp_inst c10CertHyp_inst sp tc


end R3C9BranchB
