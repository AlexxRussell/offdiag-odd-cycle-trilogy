module

public import OffDiagTrilogy.ABSevenCenter

@[expose] public section

open SimpleGraph Finset UniformBridge UniformBridge.HallPaths C11Stability.CorePath
open scoped Classical

namespace OffDiagOdd.Bridge.Seven

variable {V : Type} {R B G : SimpleGraph V} {A P Q J : Finset V} {m t l : ℕ}

/-- If the center has no blue edge to the other part, place it with
the larger of the two residual cliques and use the complete crossing. -/
lemma universal (f : Board R B G 3 m t l P Q J) (big : 10 ≤ m)
    {s : V} (hs : s ∈ P) (none : ¬ ∃ q ∈ Q, B.Adj s q)
    (core : ∀ a ∈ P, ∀ q ∈ Q, a ≠ s → q ≠ s → B.Adj a q) :
    ∃ P' Q' A', Position R B G m t l P' Q' J A' := by
  have g := f.flip.move hs (fun q hq a ha u v => (core a ha q hq v u).symm)
    (fun ⟨q,hq,e⟩ => none ⟨q,hq,e.symm⟩)
  have fullB (a) (ha : a ∈ P.erase s) (q) (hq : q ∈ Q) :=
    core a (mem_of_mem_erase ha) q hq (mem_erase.mp ha).1 (apart f.pq.symm hq hs)
  have := C11Stability.clique_bound (by decide : 3 ≤ 3) f.c.noG f.lay.cp
  have := C11Stability.clique_bound (by decide : 3 ≤ 3) f.c.noG g.lay.cp
  have := f.size
  have := g.size
  obtain ⟨z,live⟩ := Live.complete (by omega) (by omega) fullB
  have good (x) (hx : x ∈ J) : Good B G (P.erase s) x ∨ Good B G Q x := by
    by_cases h : ((P.erase s).filter (B.Adj x)).card = 0
    · exact .inl (.inl h)
    exact .inr (.inl (opposite_empty f.c (f.pq.mono_left (erase_subset _ _))
      (f.pj.mono_left (erase_subset _ _)) f.qj (by omega) (by omega) fullB hx h))
  rcases le_total Q.card (P.erase s).card with h|h
  · exact ⟨P,Q,P.erase s,f,big,erase_subset _ _,h,⟨z,live⟩,good,fun _ =>
      ⟨s,hs,rfl,g.lay.cp,fullB⟩⟩
  refine ⟨insert s Q,P.erase s,Q,g,big,subset_insert _ _,h,⟨z,live.flip⟩,
    fun x hx => (good x hx).symm,fun _ => ⟨s,mem_insert_self _ _,?_,?_,?_⟩⟩
  · rw [erase_insert (disjoint_left.mp f.pq hs)]
  · rw [insert_erase hs]
    exact f.lay.cp
  · exact fun q hq a ha => (fullB a ha q hq).symm

lemma normalize (f : Board R B G 3 m t l P Q J) (big : 10 ≤ m) (le : Q.card ≤ P.card)
    (np : P.card ≤ 6) : ∃ P' Q' A', Position R B G m t l P' Q' J A' := by
  obtain ⟨s,_,core⟩ := f.clean
  have := f.size
  by_cases left : s ∈ P → ∃ q ∈ Q, B.Adj s q
  · by_cases right : s ∈ Q → ∃ a ∈ P, B.Adj a s
    · have live : Live B P Q s := ⟨core,left,right⟩
      exact ⟨P,Q,P,f,big,Subset.rfl,le,⟨s,live⟩,
        f.good_either le_rfl (by omega) (by omega) live,fun h => (h rfl).elim⟩
    obtain ⟨hs,none⟩ := Classical.not_imp.mp right
    exact universal f.flip big hs (fun ⟨a,ha,e⟩ => none ⟨a,ha,e.symm⟩)
      (fun q hq a ha u v => (core a ha q hq v u).symm)
  obtain ⟨hs,none⟩ := Classical.not_imp.mp left
  exact universal f big hs none core

lemma eliminate (p : Position R B G m t l P Q J A) : False := by
  by_cases h : 5 ≤ Q.card
  · exact balanced p h
  have := p.sizes
  have := p.f.size
  have := p.big
  have nq : Q.card = 4 := by omega
  have np : P.card = 6 := by omega
  by_cases enough : A = P ∨ 4 ≤ (goodSet B G A J).card
  · exact finish_single p.f np nq p.sub (heavy_sub _ _ _) p.blue.1 p.blue.2.1
      (first_pool p np enough)
  exact center p np nq (not_or.mp enough).1 (by omega)

theorem order25 [Fintype V] (n : Fintype.card V = 25) : Eliminates V 3 := by
  intro R B G I t l c red big
  obtain ⟨B',G',P,Q,J,f,le,np⟩ :=
    OffDiagOdd.Bridge.initial_frame le_rfl n c red rfl big
  obtain ⟨_,_,_,p⟩ := normalize f big le np
  exact eliminate p

end OffDiagOdd.Bridge.Seven
