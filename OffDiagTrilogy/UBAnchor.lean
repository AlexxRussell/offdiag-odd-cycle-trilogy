module

public import OffDiagTrilogy.UBBase

@[expose] public section

/-!
The forest may lose an endpoint pair when the initial anchor omits a center.
Count all the original paths for the width bound, then use the surviving pairs
for Hall's theorem. The result uses the initial anchor as a support bound.
-/

open SimpleGraph Finset
open scoped Classical

namespace UniformBridge.Reduction

abbrev Trim (V : Type) (k : ℕ) : Prop :=
  ∀ {G : SimpleGraph V} {P W A : Finset V} {a : ℕ},
    a ≤ k - 1 → P.card + a = 2*k → ¬ cycleGraph (2*k+1) ⊑ G →
    IsCliqueSet G P → Disjoint P W → A ⊆ P → P.card ≤ A.card + 1 →
    ∃ L I : Finset V, ∃ t₀ : ℕ, ∃ T : Finset (Finset V),
      L ⊆ W ∧ I ⊆ P ∧ L.card ≤ a ∧ I.card + t₀ = L.card ∧
      (0 < L.card → 0 < t₀) ∧ T.card ≤ t₀ ∧
      (∀ D ∈ T, D ⊆ A \ I ∧ D.card = 2) ∧
      (∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E) ∧
      (∀ x ∈ W \ L, ((A \ I).filter (G.Adj x)).card ≤ 1 ∨
        (A \ I).filter (G.Adj x) ∈ T)

abbrev Hall (V : Type) (k : ℕ) : Prop :=
  ∀ {R B G : SimpleGraph V} {A U H : Finset V} {T : Finset (Finset V)} {j : ℕ} {u v : V},
    2 ≤ j → j ≤ k → Disjoint A U → u ∈ U → v ∈ U → u ≠ v →
    H ⊆ U → u ∉ H → v ∉ H → 2*(k-1) ≤ H.card →
    (∀ x ∈ U, ∀ z ∈ A, R.Adj x z ∨ B.Adj x z ∨ G.Adj x z) →
    (∀ D ∈ T, D ⊆ A ∧ D.card = 2) →
    (∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E) →
    (k = 4 → T.card ≤ 1) →
    (∀ x ∈ U, (A.filter (B.Adj x)).card ≤ 1 ∧
      ((A.filter (G.Adj x)).card ≤ 1 ∨ A.filter (G.Adj x) ∈ T)) →
    ((k+3 ≤ A.card ∧ k+2+T.card ≤ A.card) ∨
      (k+2 ≤ A.card ∧ k+1+T.card ≤ A.card ∧
        ∀ x ∈ H, (A.filter (B.Adj x)).card = 0 ∨ (A.filter (G.Adj x)).card = 0)) →
    HasSimplePathIn R (A ∪ U) (2*j) u v

variable {V : Type} {R B G : SimpleGraph V} {A P J U D C : Finset V} {k m a : ℕ}

/-- A uniform family of paths, with both endpoints prescribed. -/
def Paths (R : SimpleGraph V) (A U : Finset V) (k : ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
    HasSimplePathIn R (A ∪ U) (2*j) u v

private lemma restrict_degree (sub : C ⊆ A) (F : SimpleGraph V) (x : V) :
    (C.filter (F.Adj x)).card ≤ (A.filter (F.Adj x)).card :=
  card_le_card fun _ hz =>
    mem_filter.mpr ⟨sub (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩

private lemma helpers {u v : V} (n : 2*k ≤ D.card) :
    2*(k-1) ≤ (D \ {u,v}).card := by
  have := le_card_sdiff ({u,v} : Finset V) D
  have h := card_insert_le u ({v} : Finset V)
  rw [card_singleton] at h
  omega

/-- A surviving good row is still designated after deleting internal columns. -/
private lemma designated {L : Finset V} (ca : C ⊆ A) :
    goodSet B G A J \ L ⊆ (J \ heavy B A J) \ L ∧
    ∀ x ∈ goodSet B G A J \ L,
      (C.filter (B.Adj x)).card = 0 ∨ (C.filter (G.Adj x)).card = 0 := by
  constructor
  · intro x hx
    obtain ⟨hx, out⟩ := mem_sdiff.mp hx
    obtain ⟨hj, hg⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj, ?_⟩, out⟩
    intro bad
    have h : 2 ≤ (A.filter (B.Adj x)).card := (mem_filter.mp bad).2
    rcases hg with h₁ | ⟨h₁, _⟩ <;> omega
  · intro x hx
    have hg : Good B G A x := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have := restrict_degree ca B x
    have := restrict_degree ca G x
    rcases hg with h | ⟨_, h⟩ <;> omega

/-- Choose the helper pool before excluding the endpoints. -/
private lemma helper_pool {L I : Finset V} {t₀ t : ℕ}
    (hk : 4 ≤ k) (np : P.card + a = 2*k) (na : P.card ≤ A.card + 1)
    (loss : L.card ≤ a) (ni : I.card + t₀ = L.card) (nonempty : 0 < L.card → 0 < t₀)
    (pairs : t ≤ t₀) (nu : 2*k ≤ ((J \ heavy B A J) \ L).card)
    (width : 0 < a → 2*a + (P.card - A.card) + 2 ≤ k ∨
      (2*a + (P.card - A.card) + 1 ≤ k ∧ 5*k ≤ 2*(goodSet B G A J).card)) :
    ∃ D ⊆ (J \ heavy B A J) \ L, 2*k ≤ D.card ∧
      ((k+3 ≤ (A \ I).card ∧ k+2+t ≤ (A \ I).card) ∨
       (k+2 ≤ (A \ I).card ∧ k+1+t ≤ (A \ I).card ∧
         ∀ x ∈ D, ((A \ I).filter (B.Adj x)).card = 0 ∨
           ((A \ I).filter (G.Adj x)).card = 0)) := by
  have cols := le_card_sdiff I A
  by_cases ha : a = 0
  · exact ⟨_, Subset.rfl, nu, .inl ⟨by omega, by omega⟩⟩
  have spare : 1 ≤ a - L.card + t₀ := by
    by_cases h : 0 < L.card
    · have := nonempty h
      omega
    omega
  rcases width (Nat.pos_of_ne_zero ha) with wide | ⟨balanced, many⟩
  · exact ⟨_, Subset.rfl, nu, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨sub, des⟩ := designated (J := J) (B := B) (G := G) (L := L)
    (show A \ I ⊆ A from sdiff_subset)
  have := le_card_sdiff L (goodSet B G A J)
  exact ⟨_, sub, by omega, .inr ⟨by omega, by omega, des⟩⟩

/-- Trim on P, then restrict to A. Both applications of this lemma have
at least `2*k` rows left even after the largest permitted loss. -/
lemma anchor (trim : Trim V k) (hall : Hall V k) (hk : 4 ≤ k)
    (c : Colors R B G k m) (ha : 2*a ≤ k-1) (np : P.card + a = 2*k)
    (cl : IsCliqueSet G P) (pj : Disjoint P J) (ap : A ⊆ P) (na : P.card ≤ A.card + 1)
    (nw : 2*k + a ≤ (J \ heavy B A J).card)
    (width : 0 < a → 2*a + (P.card - A.card) + 2 ≤ k ∨
      (2*a + (P.card - A.card) + 1 ≤ k ∧ 5*k ≤ 2*(goodSet B G A J).card)) :
    ∃ U ⊆ J \ heavy B A J, (J \ heavy B A J).card ≤ U.card + a ∧
      Paths R A U k ∧
      (a = 0 → ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) := by
  let W := J \ heavy B A J
  obtain ⟨L,I,t₀,T,lw,_,loss,ni,pos,pairs,ends,sep,green⟩ :=
    trim (a := a) (W := W) (by omega) np c.noG cl (pj.mono_right sdiff_subset) ap na
  let U := W \ L
  let C := A \ I
  have ca : C ⊆ A := sdiff_subset
  have uw : U ⊆ W := sdiff_subset
  have au := pj.mono ap (uw.trans sdiff_subset)
  have cu := au.mono_left ca
  have count : U.card + L.card = W.card := card_sdiff_add_card_eq_card lw
  change 2*k + a ≤ W.card at nw
  have nu : 2*k ≤ U.card := by omega
  have blue (x) (hx : x ∈ U) : (A.filter (B.Adj x)).card ≤ 1 := by
    obtain ⟨hj, out⟩ := mem_sdiff.mp (uw hx)
    by_contra! bad
    exact out (mem_filter.mpr ⟨hj,bad⟩)
  obtain ⟨D,du,nd,width'⟩ := helper_pool hk np na loss ni pos pairs nu width
  refine ⟨U, uw, show W.card ≤ U.card + a by omega, ?_, ?_⟩
  · intro j hj jk u hu v hv ne
    let H := D \ {u,v}
    have rows (x) (hx : x ∈ U) :=
      And.intro ((restrict_degree ca B x).trans (blue x hx)) (green x hx)
    have p : HasSimplePathIn R (C ∪ U) (2*j) u v := by
      refine hall (H := H) hj jk cu hu hv ne (sdiff_subset.trans du)
        (by simp [H]) (by simp [H]) (helpers nd)
        (fun x hx z hz => c.cover x z (apart cu.symm hx hz)) ends sep
        (by intro four; omega) rows ?_
      exact width'.imp_right fun ⟨h₁,h₂,h₃⟩ =>
        ⟨h₁,h₂,fun x hx => h₃ x (mem_sdiff.mp hx).1⟩
    exact C11Stability.CorePath.Segment.mono p (union_subset_union ca Subset.rfl)
  · intro zero x hx
    have emptyI : I = ∅ := card_eq_zero.mp (by omega)
    have emptyT : T = ∅ := card_eq_zero.mp (by omega)
    have g := green x hx
    simp only [emptyI, sdiff_empty, emptyT, notMem_empty, or_false] at g
    have hg : (A.filter (G.Adj x)).card ≤ 1 := by simpa using g
    have := c.count (disjoint_left.mp au.symm hx)
    have := blue x hx
    omega


end UniformBridge.Reduction
