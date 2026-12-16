module

public import OffDiagTrilogy.UBCases
public import OffDiagTrilogy.UBPrepare

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace UniformBridge.Reduction

variable {V : Type} [Fintype V] {k : ℕ}

private lemma other_colors (i : Fin 3) :
    ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∀ t : Fin 3, t = i ∨ t = j ∨ t = l := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

/-- Maximize over all colours and independent sets at once. The maximizing
colour is red. The structural theorem chooses the order of the other two. -/
lemma maximum_bound (hk : 4 ≤ k) (n : Fintype.card V = 8*k+1)
    (trim : Trim V k) (hall : Hall V k) (few : Few V k) (tight : Tight V k)
    (c : Fin 3 → SimpleGraph V)
    (hcov : ∀ u v : V, u ≠ v → ∃ i : Fin 3, (c i).Adj u v)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ u v : V, ¬ ((c i).Adj u v ∧ (c j).Adj u v))
    (hno : ∀ i : Fin 3, ¬ (cycleGraph (2*k+1) ⊑ c i)) :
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
  obtain ⟨b,g,rb,rg,bg,all'⟩ := other_colors r
  have cov (x y : V) (ne : x ≠ y) :
      (c r).Adj x y ∨ (c b).Adj x y ∨ (c g).Adj x y := by
    obtain ⟨l,e⟩ := hcov x y ne
    rcases all' l with h | h | h
    · exact .inl (h ▸ e)
    · exact .inr (.inl (h ▸ e))
    · exact .inr (.inr (h ▸ e))
  have colors : Colors (c r) (c b) (c g) k T.card :=
    ⟨hno r,hno b,hno g,bound r,bound b,bound g,cov,
      hdisj r b rb,hdisj r g rg,hdisj b g bg⟩
  obtain ⟨B,G,P,Q,J,A,a,d,f,np,nq,le,sum,ap,na,blue,ny,second,width⟩ :=
    prepare_frame hk n colors red rfl big
  have rows : Rows V k := by
    intro R B G Q Y m col
    exact stability_rows hk col
  exact eliminate_frame trim hall few rows tight hk f np nq le sum ap na blue ny second width


end UniformBridge.Reduction
