module

public import OffDiagTrilogy.C11FiniteOrders
public import OffDiagTrilogy.C11SparseBranchB
public import OffDiagTrilogy.C11DensePaths
public import OffDiagTrilogy.C11Remainder

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal

theorem dense_branchA_le_260 (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 11 ⊑ G))
    (halpha : ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15)
    (hs : ∃ A B : Finset (Fin 41), DenseSeed G A B) :
    G.edgeFinset.card ≤ 260 := by
  refine dense_of_paths_remainders hno halpha hs (fun _ _ s => s.corePaths) ?_ ?_
  · exact fun T _ hi => unrestricted_le_F0 (noEleven hno T) hi
  · exact fun T _ _ free => sparse_hereditary (noEleven hno T) (fun I _ => halpha I) free

theorem edge_le_273 (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 11 ⊑ G))
    (halpha : ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15) :
    G.edgeFinset.card ≤ 273 := by
  by_cases hs : ∃ A B : Finset (Fin 41), DenseSeed G A B
  · exact (dense_branchA_le_260 G hno halpha hs).trans (by decide)
  · exact sparse_branchB_le_273 G hno halpha (fun A B seed => hs ⟨A,B,seed⟩)

end C11Extremal
