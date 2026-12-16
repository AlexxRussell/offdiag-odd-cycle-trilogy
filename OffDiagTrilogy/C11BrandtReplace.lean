module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

/-!
# Replacing one vertex of a twelve-cycle

Choose a twelve-cycle spanning the most edges. An exterior vertex seeing
one parity class in full can replace any vertex of the other class. Each
replaced vertex must therefore have degree at least six on the cycle.
-/

open Finset
namespace C11Extremal.Brandt
set_option maxHeartbeats 1200000

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {f : Fin 12 → V} {x : V}

def MaxRim (G : Graph) [DecidableRel G.Adj] (S : VS) (f : Fin 12 → V) : Prop :=
  ∀ g : Fin 12 → V, Cyc G S g → edges G (verts g) ≤ edges G (verts f)

private lemma maximize {α : Type} [Fintype α] (P : α → Prop) (w : α → ℕ)
    (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → w j ≤ w i := by
  classical
  let T := univ.filter P
  have hn : T.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, h⟩ := exists_max_image T w hn
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => h j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

theorem max_rim (c : Cyc G S f) : ∃ g : Fin 12 → V, Cyc G S g ∧ MaxRim G S g :=
  maximize (Cyc G S) (fun g => edges G (verts g)) ⟨f,c⟩

private lemma deg_exchange {A : VS} {u : V} (hn : ¬ G.Adj x u) :
    deg G (insert x (A.erase u)) x = deg G A x := by
  apply congrArg Finset.card
  ext y
  by_cases h : y = u
  · simp [h,hn]
  by_cases hx : y = x
  · simp [hx]
  simp [h,hx]

theorem replace_degree (c : Cyc G S f) (mx : MaxRim G S f)
    (hx : x ∈ S \ verts f) (i : Fin 12) (hxi : ¬ G.Adj x (f i))
    (left : G.Adj x (f (i-1))) (right : G.Adj x (f (i+1))) :
    deg G (verts f) x ≤ deg G (verts f) (f i) := by
  let g := fun j : Fin 12 => if j = i then x else f j
  have nx (j) : x ≠ f j := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ vm f j)
  have cg : Cyc G S g := by
    constructor
    · intro j k h
      unfold g at h
      split_ifs at h <;> first
        | exact c.inj h | exact (nx _ h).elim
        | exact (nx _ h.symm).elim | exact Eq.trans ‹j = i› (Eq.symm ‹k = i›)
    · intro j
      unfold g
      split
      · exact (mem_sdiff.mp hx).1
      · exact c.mem _
    · intro j
      by_cases h : j = i
      · subst j
        have hn : step i ≠ i := (by decide : ∀ j : Fin 12, step j ≠ j) i
        have he : step i = i + 1 := (by decide : ∀ j : Fin 12, step j = j+1) i
        rw [show g i = x by simp [g],show g (step i) = f (step i) from if_neg hn,he]
        exact right
      by_cases he : step j = i
      · have hj : j = i - 1 := by
          rw [← he]
          exact (by decide : ∀ j : Fin 12, j = step j - 1) j
        rw [show g j = f j from if_neg h,he,show g i = x by simp [g],hj]
        exact left.symm
      rw [show g j = f j from if_neg h,show g (step j) = f (step j) from if_neg he]
      exact c.adj j
  have ge : verts g = insert x ((verts f).erase (f i)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      by_cases h : j = i
      · exact mem_insert.mpr (.inl (if_pos h))
      rw [show g j = f j from if_neg h]
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨c.inj.ne h,vm f j⟩))
    · intro hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_image.mpr ⟨i,mem_univ _,if_pos rfl⟩
      obtain ⟨hne,hm⟩ := mem_erase.mp hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨j,mem_univ _,if_neg (fun h => hne (congrArg f h))⟩
  have hx' : x ∉ (verts f).erase (f i) := fun h => (mem_sdiff.mp hx).2 (mem_of_mem_erase h)
  have sub := mx g cg
  have ins := erase_edges G (mem_insert_self x ((verts f).erase (f i)))
  rw [erase_insert hx',deg_exchange hxi] at ins
  rw [ge,ins,erase_edges G (vm f i)] at sub
  omega

theorem full_parity_dense (c : Cyc G S f) (mx : MaxRim G S f)
    (hx : x ∈ S \ verts f) (hd : deg G (verts f) x = 6)
    (same : ∀ i j : Fin 12, i.val%2 = j.val%2 → ¬ G.Adj (f i) (f j))
    (pattern : ∃ b : ℕ, b < 2 ∧ ∀ i : Fin 12, G.Adj x (f i) ↔ i.val % 2 = b) :
    36 ≤ edges G (verts f) := by
  obtain ⟨b,hb,h⟩ := pattern
  let B := (verts f).filter fun v => ¬ G.Adj x v
  have bc : B.card = 6 := by
    have hp := card_filter_add_card_filter_not (s := verts f) (G.Adj x)
    rw [vc c.inj] at hp
    change deg G (verts f) x + B.card = 12 at hp
    omega
  have sub : B ⊆ verts f := filter_subset _ _
  have ind : Ind G B := by
    intro u hu v hv
    obtain ⟨hu,hn⟩ := mem_filter.mp hu
    obtain ⟨hv,hm⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [h] at hn hm
    exact same i j (by omega)
  have dl (v) (hv : v ∈ B) : 6 ≤ deg G (verts f) v := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hi : i.val%2 ≠ b := mt (h i).mpr hn
    have dif : ∀ j : Fin 12, (j-1).val%2 ≠ j.val%2 ∧ (j+1).val%2 ≠ j.val%2 := by decide
    have := dif i
    rw [← hd]
    exact replace_degree c mx hx i hn ((h _).mpr (by omega)) ((h _).mpr (by omega))
  have low : B.card * 6 ≤ crossEdges G B (verts f) := by
    rw [crossEdges_eq_sum_deg]
    simpa using (sum_le_sum dl : ∑ _ ∈ B, 6 ≤ ∑ v ∈ B, deg G (verts f) v)
  have split := crossEdges_union_right G (S := B) (disjoint_sdiff : Disjoint B (verts f \ B))
  rw [union_sdiff_of_subset sub] at split
  have z : crossEdges G B B = 0 := orderedEdgesIn_indep_eq_zero G ind
  rw [bc,split,z,crossEdges_comm] at low
  rw [split_sub G sub]
  omega

end C11Extremal.Brandt
