module

public import OffDiagTrilogy.C11BrandtChecks

@[expose] public section

open Finset
namespace C11Extremal.Brandt
open Cert
set_option maxHeartbeats 2500000

variable {G : Graph} {S : VS} {f : Fin 12 → V} {x y z : V}

/-- Three exterior vertices forming a triangle can close rim arcs of length seven or eight. -/
private lemma arc_triangle (c : Cyc G S f) (no : ¬ HasC G S 11)
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hz : z ∈ S \ verts f)
    (a : G.Adj x y) (b : G.Adj y z) (e : G.Adj z x)
    (i : Fin 12) (l : ℕ) (hl : l = 7 ∨ l = 8)
    (u : G.Adj x (f i)) (v : G.Adj y (f (i + ⟨l,by omega⟩))) : False := by
  have nx (j) : f j ≠ x := fun h => (mem_sdiff.mp hx).2 (h ▸ vm f j)
  have ny (j) : f j ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ vm f j)
  have nz (j) : f j ≠ z := fun h => (mem_sdiff.mp hz).2 (h ▸ vm f j)
  let g : Fin 11 → V := fun j =>
    if j.val = 10 then x else if j.val = l+1 then y else if h : j.val ≤ l
    then f (i+⟨j.val,by omega⟩) else z
  apply no
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j k h
    unfold g at h
    split_ifs at h <;> first
      | exact Fin.ext (by omega)
      | exact Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) (add_left_cancel (c.inj h)))
      | exact (a.ne h).elim | exact (a.ne h.symm).elim
      | exact (b.ne h).elim | exact (b.ne h.symm).elim
      | exact (e.ne h).elim | exact (e.ne h.symm).elim
      | exact (nx _ h).elim | exact (nx _ h.symm).elim
      | exact (ny _ h).elim | exact (ny _ h.symm).elim
      | exact (nz _ h).elim | exact (nz _ h.symm).elim
  · intro j
    unfold g
    split_ifs <;> first
      | exact (mem_sdiff.mp hx).1 | exact (mem_sdiff.mp hy).1
      | exact (mem_sdiff.mp hz).1 | exact c.mem _
  · intro j
    by_cases h : j.val < l
    · have hj : (step j).val = j.val+1 := by rw [step_val, if_pos (by omega)]
      simp only [g, if_neg (show j.val ≠ 10 by omega), if_neg (show j.val ≠ l+1 by omega),
        if_neg (show (step j).val ≠ 10 by omega), if_neg (show (step j).val ≠ l+1 by omega),
        dif_pos (show j.val ≤ l by omega), dif_pos (show (step j).val ≤ l by omega)]
      exact rim_shift c _ _ _ hj
    have jt : j.val = l ∨ j.val = l+1 ∨ j.val = 9 ∨ j.val = 10 := by omega
    rcases hl with rfl|rfl <;> rcases jt with h|h|h|h <;>
      simp [g, step_val, h] <;> first | exact a.symm | exact b | exact e | exact v.symm | exact u

private lemma bad_dist (c : Cyc G S f) (no : ¬ HasC G S 11)
    (p : Fin 3 → V) (hp : ∀ a, p a ∈ S \ verts f)
    (h : ∀ a b, a ≠ b → G.Adj (p a) (p b)) (a b : Fin 3) (i j : Fin 12)
    (hi : G.Adj (p a) (f i)) (hj : G.Adj (p b) (f j)) :
    compatible (12*a.val+i.val) (12*b.val+j.val) = true := by
  have dist : ∀ a b : Fin 3, ∀ i j : Fin 12,
      compatible (12*a.val+i.val) (12*b.val+j.val) = true ∨
      (a = b ∧ (j = i+9 ∨ i = j+9)) ∨
      (a ≠ b ∧ (j = i+8 ∨ i = j+8 ∨ j = i+7 ∨ i = j+7)) := by decide +kernel
  rcases dist a b i j with r|⟨rfl,rfl|rfl⟩|⟨hn,hh⟩
  · exact r
  · exact (no (exterior_arc c (hp a) i 9 (by decide) hi hj)).elim
  · exact (no (exterior_arc c (hp a) j 9 (by decide) hj hi)).elim
  obtain ⟨d,had,hbd⟩ := (by decide : ∀ a b : Fin 3, a ≠ b → ∃ d, a ≠ d ∧ b ≠ d) a b hn
  have ab := h a b hn
  have bd := h b d hbd
  have da := h d a had.symm
  exfalso
  rcases hh with rfl|rfl|rfl|rfl
  · exact arc_triangle c no (hp a) (hp b) (hp d) ab bd da i 8 (.inr rfl) hi hj
  · exact arc_triangle c no (hp b) (hp a) (hp d) ab.symm da.symm bd.symm j 8 (.inr rfl) hj hi
  · exact arc_triangle c no (hp a) (hp b) (hp d) ab bd da i 7 (.inl rfl) hi hj
  · exact arc_triangle c no (hp b) (hp a) (hp d) ab.symm da.symm bd.symm j 7 (.inl rfl) hj hi

variable [DecidableRel G.Adj]

theorem triangle_bound (c : Cyc G S f) (no : ¬ HasC G S 11)
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (hz : z ∈ S \ verts f)
    (a : G.Adj x y) (b : G.Adj y z) (e : G.Adj z x) :
    deg G (verts f) x + deg G (verts f) y + deg G (verts f) z ≤ 9 := by
  let p : Fin 3 → V := ![x,y,z]
  have hp : ∀ i, p i ∈ S \ verts f := by
    intro i; fin_cases i <;> first | exact hx | exact hy | exact hz
  have h : ∀ i j, i ≠ j → G.Adj (p i) (p j) := by
    intro i j ne; fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact a | exact b | exact e | exact a.symm | exact b.symm | exact e.symm
  let M := fun i => univ.filter fun j : Fin 12 => G.Adj (p i) (f j)
  let D := (univ : Finset (Fin 3)).sigma M
  let g := fun q : (Σ _ : Fin 3, Fin 12) => 12*q.1.val + q.2.val
  have gi : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    dsimp [g] at eq
    have : i = k := Fin.ext (by omega)
    have : j = l := Fin.ext (by omega)
    congr
  have pairs : ∀ i ∈ D.image g, ∀ j ∈ D.image g, i < j → compatible i j = true := by
    intro i hi j hj _
    obtain ⟨⟨k,u⟩,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨l,v⟩,hv,rfl⟩ := mem_image.mp hj
    exact bad_dist c no p hp h _ _ _ _ (mem_filter.mp (mem_sigma.mp hu).2).2
      (mem_filter.mp (mem_sigma.mp hv).2).2
  have hc (i) (hi : i ∈ D.image g) : i ∈ ([] : List ℕ) ∨ i ∈ List.range 36 := by
    obtain ⟨⟨k,u⟩,hu,rfl⟩ := mem_image.mp hi
    right
    rw [List.mem_range]
    dsimp [g]
    omega
  obtain ⟨T,nd,he,ok⟩ := explore_sound pairs (by simp) (by simp) hc
    (by simp) List.pairwise_lt_range triangleCheck
  have hle : (D.image g).card ≤ 9 := by
    rw [← he,List.toFinset_card_of_nodup nd]; exact of_decide_eq_true ok
  unfold D at hle
  rw [card_image_of_injective _ gi,card_sigma,Fin.sum_univ_three] at hle
  rw [verts,deg_image G f c.inj,deg_image G f c.inj,deg_image G f c.inj]
  exact hle

end C11Extremal.Brandt
