module

public import OffDiagTrilogy.ABBlue

@[expose] public section

open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {k m t ℓ : ℕ} {P Q J A T : Finset V}

/-- Choose the larger residual part as the anchor before forming either
heavy set. At the minimum order m = 3k+1, use the number of good rows
to break a tie between the two residual parts. -/
structure Anchor (R B G : SimpleGraph V) (k m t ℓ : ℕ) (P Q J A : Finset V) : Prop where
  frame : Board R B G k m t ℓ P Q J
  sub : A ⊆ P
  loss : P.card ≤ A.card + 1
  order : Q.card ≤ A.card
  live : ∃ s, Live B A Q s
  many : m = 3*k+1 → A.card = Q.card → 5*k ≤ 2*(goodSet B G A J).card

private lemma Board.min_side (f : Board R B G k m t ℓ P Q J) (hk : 3 ≤ k) (big : 3*k+1 ≤ m) :
    k+1 ≤ Q.card := by
  have := C11Stability.clique_bound (by omega) f.c.noG f.lay.cp
  have := f.size
  omega

/-- Both orientations keep J fixed. In the second frame the optional extra
vertex belongs to T instead of P. The choice gives Q.card ≤ A.card even
when the original cliques have equal size and one center must be omitted. -/
private lemma choose_orientation (f : Board R B G k m t ℓ P Q J) (g : Board R B G k m t ℓ T A J)
    (ap : A ⊆ P) (qt : Q ⊆ T) (loss : P.card ≤ A.card+1) {s : V} (l : Live B A Q s)
    (many : m = 3*k+1 →
      5*k ≤ 2*(goodSet B G A J).card ∨ 5*k ≤ 2*(goodSet B G Q J).card) :
    ∃ P' Q' A', Anchor R B G k m t ℓ P' Q' J A' := by
  have choice :
      (Q.card ≤ A.card ∧ (m = 3*k+1 → A.card = Q.card → 5*k ≤ 2*(goodSet B G A J).card)) ∨
      (A.card ≤ Q.card ∧ (m = 3*k+1 → Q.card = A.card → 5*k ≤ 2*(goodSet B G Q J).card)) := by
    by_cases h : m = 3*k+1
    · have := many h
      omega
    · omega
  rcases choice with ⟨le,h⟩ | ⟨le,h⟩
  · exact ⟨P,Q,A,f,ap,loss,le,⟨s,l⟩,h⟩
  · have := f.size
    have := g.size
    exact ⟨T,A,Q,g,qt,by omega,le,⟨s,l.flip⟩,h⟩

/-- A center with no blue neighbor can be grouped with either residual
clique. Moving it produces the second frame needed for the comparison. -/
private lemma choose_universal (hk : 3 ≤ k) (big : 3*k+1 ≤ m) (f : Board R B G k m t ℓ P Q J)
    {s : V} (hs : s ∈ P) (none : ¬ ∃ q ∈ Q, B.Adj s q)
    (core : ∀ p ∈ P, ∀ q ∈ Q, p ≠ s → q ≠ s → B.Adj p q) :
    ∃ P' Q' A', Anchor R B G k m t ℓ P' Q' J A' := by
  have g := f.flip.move hs (fun q hq p hp a b => (core p hp q hq b a).symm)
    (fun ⟨q,hq,e⟩ => none ⟨q,hq,e.symm⟩)
  have full (p) (hp : p ∈ P.erase s) (q) (hq : q ∈ Q) : B.Adj p q :=
    core p (mem_of_mem_erase hp) q hq (mem_erase.mp hp).1 (apart f.pq.symm hq hs)
  have na := g.min_side hk big
  have nq := f.min_side hk big
  obtain ⟨z,l⟩ := Live.complete (by omega) (by omega) full
  refine choose_orientation f g (erase_subset _ _) (subset_insert _ _)
    (by rw [card_erase_of_mem hs]; omega) l ?_
  intro hm
  have := f.total
  exact OffDiagOdd.Bridge.good_side_D2 (f.c.rangeB hk).1 (f.c.rangeB hk).2 f.c.noB
    (f.pq.mono_left (erase_subset _ _)) g.lay.iq f.lay.iq (by omega) (by omega) (by omega) full

/-- Normalize by a single transfer if necessary. A live center stays in
its clique and both full cliques remain available as possible anchors. -/
theorem select_anchor (hk : 3 ≤ k) (big : 3*k+1 ≤ m) (f : Board R B G k m t ℓ P Q J) :
    ∃ P' Q' A', Anchor R B G k m t ℓ P' Q' J A' := by
  obtain ⟨s,_,core⟩ := f.clean
  by_cases left : s ∈ P → ∃ q ∈ Q, B.Adj s q
  · by_cases right : s ∈ Q → ∃ p ∈ P, B.Adj p s
    · have l : Live B P Q s := ⟨core,left,right⟩
      refine choose_orientation f f.flip Subset.rfl Subset.rfl (by omega) l ?_
      intro hm
      have := f.total
      exact OffDiagOdd.Bridge.good_side_D1 hk f (f.flip.min_side hk big) (f.min_side hk big) (by omega) l
    · obtain ⟨hs,none⟩ := Classical.not_imp.mp right
      exact choose_universal hk big f.flip hs
        (fun ⟨p,hp,e⟩ => none ⟨p,hp,e.symm⟩)
        (fun q hq p hp a b => (core p hp q hq b a).symm)
  · obtain ⟨hs,none⟩ := Classical.not_imp.mp left
    exact choose_universal hk big f hs none core

/-- The reverse heavy set has size at most m - |A|. Our ordering of the
residual parts makes this at most |P|, including at two full cliques. -/
lemma Anchor.reverse_bound (h : Anchor R B G k m t ℓ P Q J A)
    (hk : 3 ≤ k) (big : 3*k+1 ≤ m) :
    Disjoint (heavy B A J) (heavy B Q J) ∧ IsIndep B (A ∪ heavy B Q J) ∧
      (heavy B Q J).card ≤ P.card := by
  have f := h.frame
  have ds := f.pq.mono_left h.sub
  have da := f.pj.mono_left h.sub
  have nq := f.min_side hk big
  have na := nq.trans h.order
  obtain ⟨s,l⟩ := h.live
  obtain ⟨hl,lk⟩ := f.c.rangeB hk
  have ind := extend_heavy hl f.c.noB ds.symm f.qj da (by omega) (by omega) (f.lay.ip.mono h.sub)
    s l.flip.core l.flip.left l.flip.right
  refine ⟨(separate_heavy l hl f.c.noB ds da f.qj (by omega) (by omega)).symm,ind,?_⟩
  have bound := f.c.maxB _ ind
  rw [card_union_of_disjoint (da.mono_right (heavy_sub B Q J))] at bound
  have := f.size
  have := h.order
  omega

/-- Since k - 2a - (|P| - |A|) = (m - 3k) + (|A| - |Q|), the only
tight case has m = 3k+1 and |A| = |Q|. -/
lemma Anchor.width (h : Anchor R B G k m t ℓ P Q J A)
    (big : 3*k+1 ≤ m) {a : ℕ} (hp : P.card + a = 2*k) :
    2*a + (P.card - A.card) + 2 ≤ k ∨
    (2*a + (P.card - A.card) + 1 ≤ k ∧ 2*(goodSet B G A J).card ≥ 5*k) := by
  have := h.frame.size
  have := h.order
  have := card_le_card h.sub
  by_cases enough : 2*a + (P.card - A.card) + 2 ≤ k
  · exact .inl enough
  exact .inr ⟨by omega,h.many (by omega) (by omega)⟩

/-- Apply stability to I and choose the initial anchor. Both blue bounds
are proved on this anchor, before any columns are removed by a forest. -/
theorem prepare_frame {V : Type} [Fintype V] {k m t ℓ : ℕ} {R B G : SimpleGraph V} {I : Finset V}
    (hk : 3 ≤ k) (n : Fintype.card V = 8*k+1) (c : Palette R B G k m t ℓ)
    (red : IsIndep R I) (size : I.card = m) (big : 3*k+1 ≤ m) :
    ∃ B' G' : SimpleGraph V, ∃ P Q J A : Finset V, ∃ a b : ℕ,
      Board R B' G' k m t ℓ P Q J ∧ P.card + a = 2*k ∧ Q.card + b = 2*k ∧
      a ≤ b ∧ a+b ≤ k-1 ∧ A ⊆ P ∧ P.card ≤ A.card+1 ∧
      IsIndep B' (Q ∪ heavy B' A J) ∧ (heavy B' A J).card ≤ P.card ∧
      (a = 0 → b ≤ 1 → Disjoint (heavy B' A J) (heavy B' Q J) ∧
        IsIndep B' (A ∪ heavy B' Q J) ∧ (heavy B' Q J).card ≤ 2*k) ∧
      (0 < a → (2*a + (P.card - A.card) + 2 ≤ k) ∨
        (2*a + (P.card - A.card) + 1 ≤ k ∧ 2*(goodSet B' G' A J).card ≥ 5*k)) := by
  obtain ⟨B',G',P₀,Q₀,J,f₀,_,_⟩ := OffDiagOdd.Bridge.initial_frame hk n c red size big
  obtain ⟨P,Q,A,h⟩ := select_anchor hk big f₀
  have f := h.frame
  have np := C11Stability.clique_bound (by omega) f.c.noG f.lay.cp
  have le := h.order.trans (card_le_card h.sub)
  have nq := f.min_side hk big
  obtain ⟨s,l⟩ := h.live
  obtain ⟨hl,lk⟩ := f.c.rangeB hk
  have na := nq.trans h.order
  have ind := extend_heavy hl f.c.noB (f.pq.mono_left h.sub) (f.pj.mono_left h.sub)
    f.qj (by omega) (by omega) f.lay.iq s l.core l.left l.right
  have bound : (heavy B' A J).card ≤ P.card := by
    have hmax := f.c.maxB _ ind
    rw [card_union_of_disjoint (f.qj.mono_right (heavy_sub B' A J))] at hmax
    have := f.size
    omega
  have := f.size
  have hp : P.card + (2*k - P.card) = 2*k := by omega
  refine ⟨B',G',P,Q,J,A,2*k-P.card,2*k-Q.card,f,hp,by omega,by omega,by omega,
    h.sub,h.loss,ind,bound,?_,fun _ => h.width big hp⟩
  intro _ _
  obtain ⟨ds,rev,small⟩ := h.reverse_bound hk big
  exact ⟨ds,rev,small.trans np⟩

end OffDiagOdd.Bridge
