module

public import OffDiagTrilogy.C11CertMasks

@[expose] public section

/-! The directed shift on a 12-cycle and its equality case. -/
open SimpleGraph Finset
namespace C11Extremal.Brandt
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {f : Fin 12 → V}

/-- Traverse 0, k, ..., 11, k-2, ..., 1 using the two specified edges.
The index formula adapts the shortest-cycle construction of RemainderTableF0. -/
private def trip (k : Fin 12) (x : Fin 11) : Fin 12 :=
  if x.val = 0 then 0
  else if x.val ≤ 12 - k.val then ⟨(k.val + x.val - 1) % 12,by omega⟩
  else ⟨(k.val - 2 - (x.val - (12 - k.val + 1))) % 12,by omega⟩

private theorem trip_check : ∀ k : Fin 12, k ≠ 0 → k ≠ 1 →
    (∀ x y, trip k x = trip k y → x = y) ∧
    ∀ x, let a := trip k x; let b := trip k (step x)
      b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = k) ∨ (a = 11 ∧ b = k - 2) := by
  decide +kernel

theorem no_shift (c : Cyc G S f) (no : ¬ HasC G S 11)
    (i j : Fin 12) (a : G.Adj (f i) (f j)) : ¬ G.Adj (f (i+1)) (f (j+2)) := by
  intro b
  let z := i + 1
  let k := (j+2) - z
  have endpt : z + k = j + 2 := by unfold k; abel
  have i' : z + 11 = i := by unfold z; rw [add_assoc, show (1:Fin 12)+11 = 0 by decide,add_zero]
  have j' : z + (k - 2) = j := by rw [← add_sub_assoc,endpt,add_sub_cancel_right]
  have zero : k ≠ 0 := by
    intro e
    apply b.ne
    exact congrArg f (by change z = j+2; rw [← endpt,e,add_zero])
  have one : k ≠ 1 := by
    intro e
    apply a.ne
    exact congrArg f (by rw [← i',← j',e,show (1:Fin 12)-2 = 11 by decide])
  obtain ⟨inj,ad⟩ := trip_check k zero one
  apply no
  refine ⟨fun x => f (z + trip k x),fun _ _ he => inj _ _ (add_left_cancel (c.inj he)),
    fun _ => c.mem _,fun x => ?_⟩
  rcases ad x with h|h|⟨u,v⟩|⟨u,v⟩
  · rw [h,← add_assoc]
    exact c.adj _
  · rw [h,← add_assoc]
    exact (c.adj (z + trip k (step x))).symm
  · rw [u,v,add_zero,endpt]
    exact b
  · rw [u,v,i',j']
    exact a

private def translate (p : Fin 12 × Fin 12) := (p.1 + 1, p.2 + 2)

private lemma translated_inj : Function.Injective translate :=
  fun _ _ he => Prod.ext (add_right_cancel (Prod.mk.inj he).1)
    (add_right_cancel (Prod.mk.inj he).2)

private def twice : ℕ → Fin 12
  | 0 => 0
  | k+1 => twice k + 2

private lemma parity_forced (alt : ∀ i j, ¬ G.Adj (f i) (f j) → G.Adj (f (i+1)) (f (j+2)))
    (c : Cyc G S f) (no : ¬ HasC G S 11) (i j : Fin 12)
    (eq : i.val % 2 = j.val % 2) : ¬ G.Adj (f i) (f j) := by
  have even (k : ℕ) (a : Fin 12) : ¬ G.Adj (f a) (f (a + twice k)) := by
    induction k generalizing a with
    | zero => simp [twice]
    | succ k ih =>
      have step := no_shift c no _ _ (alt _ _ (ih (a-2)))
      rw [show a - 2 + 1 + 1 = a from (by decide : ∀ v : Fin 12, v - 2 + 1 + 1 = v) a,
        show a - 2 + twice k + 2 + 2 = a + twice (k+1) by
          rw [twice]; abel] at step
      exact step
  have cert : ∀ a b : Fin 12, a.val % 2 = b.val % 2 →
      ∃ k : Fin 6, b = a + twice k.val := by decide +kernel
  obtain ⟨k,rfl⟩ := cert i j eq
  exact even k.val i

theorem parity_seed (c : Cyc G S f)
    (h : ∀ i j, i.val % 2 = j.val % 2 → ¬ G.Adj (f i) (f j))
    (eq : edges G (verts f) = 36) :
    ∃ A ⊆ S, ∃ B ⊆ S, DenseSeed G A B := by
  let part (d : ℕ) := (univ : Finset (Fin 12)).filter fun i => i.val % 2 = d
  let A := (part 0).image f
  let B := (part 1).image f
  have cc : (part 0).card = 6 ∧ (part 1).card = 6 := by unfold part; decide
  have ca : A.card = 6 := (card_image_of_injective _ c.inj).trans cc.1
  have cb : B.card = 6 := (card_image_of_injective _ c.inj).trans cc.2
  have da : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,he⟩ := mem_image.mp hw
    have e := c.inj he
    subst j
    exact (show (1:ℕ) ≠ 0 by decide) ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hi).2)
  have ind (d : ℕ) : Ind G ((part d).image f) := by
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact h _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have union : A ∪ B = verts f := by
    have u : part 0 ∪ part 1 = univ := by ext; simp [part]; omega
    unfold A B
    rw [← image_union,u]
    rfl
  rw [← union,split_edges G da,no_edges G (ind 0),no_edges G (ind 1)] at eq
  refine ⟨A,image_subset_iff.mpr (fun i _ => c.mem i),B,
    image_subset_iff.mpr (fun i _ => c.mem i),da,ca,cb,ind 0,ind 1,?_⟩
  change 32 ≤ crossEdges G A B
  omega

theorem twelve_bound (c : Cyc G S f) (no : ¬ HasC G S 11) :
    edges G (verts f) ≤ 36 ∧ (SeedFree G S → edges G (verts f) ≤ 35) := by
  let E : Finset (Fin 12 × Fin 12) := (univ ×ˢ univ).filter fun p => G.Adj (f p.1) (f p.2)
  have ec : 2 * edges G (verts f) = E.card := by
    rw [double,verts,image_edges G _ c.inj]
    rfl
  have dis : Disjoint E (E.image translate) := by
    rw [Finset.disjoint_left]
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact no_shift c no _ _ (mem_filter.mp hq).2 (mem_filter.mp hp).2
  have ecard : (E ∪ E.image translate).card = 4 * edges G (verts f) := by
    rw [card_union_of_disjoint dis,card_image_of_injective _ translated_inj,← ec]
    omega
  have full : (univ : Finset (Fin 12 × Fin 12)).card = 144 := by simp
  have le := card_le_card (subset_univ (E ∪ E.image translate))
  refine ⟨by omega,fun hs => ?_⟩
  by_contra! gt
  have cover := eq_of_subset_of_card_le (subset_univ (E ∪ E.image translate)) (by omega)
  have alt (i j : Fin 12) (h : ¬ G.Adj (f i) (f j)) : G.Adj (f (i+1)) (f (j+2)) := by
    have m : translate (i,j) ∈ E ∪ E.image translate := by rw [cover]; exact mem_univ _
    rcases mem_union.mp m with he|he
    · exact (mem_filter.mp he).2
    obtain ⟨q,hq,e⟩ := mem_image.mp he
    obtain rfl := translated_inj e
    exact (h (mem_filter.mp hq).2).elim
  obtain ⟨A,sa,B,sb,seed⟩ := parity_seed c (parity_forced alt c no) (by omega)
  exact hs _ sa _ sb seed

end C11Extremal.Brandt
