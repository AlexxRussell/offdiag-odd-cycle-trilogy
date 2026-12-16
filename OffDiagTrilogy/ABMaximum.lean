module

public import OffDiagTrilogy.ABLarge

@[expose] public section

open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} [Fintype V] {k : ℕ}

/-- Maximize over the three colors simultaneously and assign the two cycle
lengths before applying the structural theorem on the maximizing set. -/
lemma maximum_bound (elim : Eliminates V k)
    (c : Fin 3 → SimpleGraph V)
    (hcov : ∀ u v : V, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : V, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (h0 : ¬ cycleGraph 5 ⊑ c 0)
    (h1 : ¬ cycleGraph (2*k+1) ⊑ c 1)
    (h2 : ¬ cycleGraph (2*k+1) ⊑ c 2) :
    ∀ i : Fin 3, ∀ I : Finset V, IsIndep (c i) I → I.card ≤ 3*k := by
  intro i I hi
  let candidates := (univ : Finset (Fin 3 × Finset V)).filter
    (fun p => IsIndep (c p.1) p.2)
  have mem (j : Fin 3) (S : Finset V) (h : IsIndep (c j) S) :
      (j,S) ∈ candidates := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨r,T⟩,hr,maximal⟩ := exists_max_image candidates (fun p => p.2.card) ⟨(i,I),mem i I hi⟩
  have red : IsIndep (c r) T := (mem_filter.mp hr).2
  have bound (j : Fin 3) : AlphaBound (c j) T.card :=
    fun S h => maximal (j,S) (mem j S h)
  refine (bound i I hi).trans ?_
  by_contra! big

  have cov (x y : V) (ne : x ≠ y) :
      (c 0).Adj x y ∨ (c 1).Adj x y ∨ (c 2).Adj x y := by
    obtain ⟨i,h⟩ := hcov x y ne
    fin_cases i
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  fin_cases r
  · exact elim (R := c 0) (B := c 1) (G := c 2) (t := 2) (l := k)
      ⟨.inl rfl,.inr rfl,h0,h1,h2,bound 0,bound 1,bound 2,cov,
        hdisj 0 1 (by decide),hdisj 0 2 (by decide),hdisj 1 2 (by decide)⟩ red big
  · exact elim (R := c 1) (B := c 0) (G := c 2) (t := k) (l := 2)
      ⟨.inr rfl,.inl rfl,h1,h0,h2,bound 1,bound 0,bound 2,
        fun x y h => or_left_comm.mp (cov x y h),
        hdisj 1 0 (by decide),hdisj 1 2 (by decide),hdisj 0 2 (by decide)⟩ red big
  · exact elim (R := c 2) (B := c 0) (G := c 1) (t := k) (l := 2)
      ⟨.inr rfl,.inl rfl,h2,h0,h1,bound 2,bound 0,bound 1,
        fun x y h => (or_assoc.mpr (cov x y h)).symm,
        hdisj 2 0 (by decide),hdisj 2 1 (by decide),hdisj 0 1 (by decide)⟩ red big

end OffDiagOdd.Bridge
