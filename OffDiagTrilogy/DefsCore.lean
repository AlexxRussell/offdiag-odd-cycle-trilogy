module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace OffDiagOdd

open SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` partitions the edges of `H`:
the colour classes cover `H` and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- Three-colour off-diagonal Ramsey number `R(G_0, G_1, G_2)`: the least `N` such that every
3-edge-colouring of `K_N` contains a copy of `G_0` in colour 0, `G_1` in colour 1, or `G_2` in colour 2. -/
noncomputable def offDiagRamsey3 {V₀ V₁ V₂ : Type*}
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c →
    (G₀ ⊑ c 0) ∨ (G₁ ⊑ c 1) ∨ (G₂ ⊑ c 2)}

end OffDiagOdd
