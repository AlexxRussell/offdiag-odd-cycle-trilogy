module

public import OffDiagTrilogy.C11MaskExact
public import OffDiagTrilogy.C11ShortOrders
public import OffDiagTrilogy.C11BrandtBound
public import OffDiagTrilogy.C11ClassicalLong
public import OffDiagTrilogy.C11ClassicalVoss
public import OffDiagTrilogy.C11Late

@[expose] public section

/-! Hereditary bound on subsets of Fin 41. No dense expansion lemma is used.
A shortest cycle suffices for the small-order estimates. At larger orders
a minimum-degree argument produces a long odd cycle, and the induction
uses the shortest such odd cycle and its induced exterior. -/
open SimpleGraph Finset
namespace C11Extremal

theorem twelve_estimate (G : Graph) [DecidableRel G.Adj] : TwelveEstimate G :=
  fun c no hi => Brandt.twelve_global c no hi

theorem longer_estimate (G : Graph) [DecidableRel G.Adj] : LongerEstimate G :=
  fun c lo gap hi => Brandt.long_bound c lo gap hi (chord_bound G)

theorem unrestricted_le_F0 {G : Graph} [DecidableRel G.Adj] {S : VS}
    (hn : ¬ HasC G S 11) (hi : S.card ≤ 24) : edges G S ≤ F0 S.card :=
  unrestricted_of_cycles (twelve_estimate G) (longer_estimate G) hn hi

theorem sparse_hereditary {G : Graph} [DecidableRel G.Adj] {S : VS}
    (hn : ¬ HasC G S 11) (ha : AlphaOn G S) (hs : SeedFree G S) :
    edges G S ≤ M S.card :=
  hereditary_of_cycles (twelve_estimate G) (longer_estimate G) (voss11 G)
    (late_bound G) hn ha hs

theorem sparse_branchB_le_273 (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 11 ⊑ G))
    (halpha : ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15)
    (hs : ∀ A B : Finset (Fin 41), ¬ DenseSeed G A B) :
    G.edgeFinset.card ≤ 273 := by
  have h := sparse_hereditary (noEleven hno univ) (fun I _ => halpha I)
    (fun A _ B _ => hs A B)
  rw [on_all,card_univ,Fintype.card_fin] at h
  exact h

end C11Extremal
