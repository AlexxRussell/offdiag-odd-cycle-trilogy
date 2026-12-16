module

public import OffDiagTrilogy.C11ClassicalSaturation
public import OffDiagTrilogy.C11Classical

@[expose] public section

/-! The circumference-ten extremal bound via two rounds of vertex deletion. -/
open SimpleGraph Finset
namespace C11Extremal
namespace Kopylov
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

def Core (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) (k : ℕ) :=
  ∀ x ∈ A, k ≤ deg H A x

/-- A longest path from A to B has every neighbor of its first vertex in A
and every neighbor of its last vertex in B on the path. Saturation supplies
such a long path for any missing edge. -/
lemma joined (sat : Saturated H) (hc : IsTwoConnected H)
    {A B : Finset W} {a b : ℕ} (ha : Core H A a) (hb : Core H B b) (h : 11 ≤ a + b)
    (u : W) (hu : u ∈ A) (v : W) (hv : v ∈ B) (hne : u ≠ v) : H.Adj u v := by
  classical
  by_contra na
  obtain ⟨P,p⟩ := sat.2 _ _ hne na
  let lens := (range (Fintype.card W + 1)).filter fun n =>
    ∃ L : List W, L.length = n ∧ ∃ x ∈ A, ∃ y ∈ B, Path H L x y
  have mem (L : List W) (x : W) (hx : x ∈ A) (y : W) (hy : y ∈ B) (q : Path H L x y) :
      L.length ∈ lens := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,L,rfl,x,hx,y,hy,q⟩
    have le := card_le_univ L.toFinset
    rw [List.toFinset_card_of_nodup q.1.1] at le
    omega
  obtain ⟨n,hn,mx⟩ := lens.exists_max_image id ⟨_,mem _ _ hu _ hv p⟩
  obtain ⟨L,rfl,x,hx,y,hy,q⟩ := (mem_filter.mp hn).2
  have h₁ : a ≤ deg H L.toFinset x := by
    apply (ha x hx).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz,adj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,adj⟩
    by_contra out
    have lt := mx _ (mem _ z hz y hy (q.prepend adj.symm out))
    simp at lt
  have h₂ : b ≤ deg H L.toFinset y := by
    apply (hb y hy).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz,adj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,adj⟩
    by_contra out
    have lt := mx _ (mem _ x hx z hz (q.rev.prepend adj.symm (by simpa)).rev)
    simp at lt
  obtain ⟨lp,hl,rfl,rfl⟩ := q
  obtain ⟨C,c,cl⟩ := path_lemma hc lp hl (h.trans (Nat.add_le_add h₁ h₂))
  exact sat.1 _ cl C.get (List.nodup_iff_injective_get.mp c.2.1) c.2.2

lemma min_two (hn : 11 ≤ Fintype.card W) (hc : IsTwoConnected H) :
    Core H univ 2 := by
  intro x _
  have avoid (y : W) (ne : x ≠ y) : ∃ z, z ≠ y ∧ H.Adj x z := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (univ \ ({x,y} : Finset W)).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair ne]; omega)
    simp at hu
    obtain ⟨L,lp,ly,ln,lx,lu⟩ := hc.2 y x u ne hu.2
    cases L with
    | nil => contradiction
    | cons w L =>
      cases L with
      | nil => simp at lx lu; exact (hu.1 (lu.symm.trans lx)).elim
      | cons z L =>
        change w = x at lx
        subst w
        exact ⟨z,fun e => ly (by simp [e]),(List.isChain_cons_cons.mp lp.2).1⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  obtain ⟨u,_,au⟩ := avoid w (mem_erase.mp hw).1.symm
  obtain ⟨v,ne,av⟩ := avoid u au.ne
  have sub : ({v,u} : Finset W) ⊆ univ.filter (H.Adj x) := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  exact (card_pair ne).symm.le.trans (card_le_card sub)

lemma no_core (no : ∀ C, Core H C 6 → C.card = 0) (A : Finset W) (ha : 5 ≤ A.card) :
    edges H A ≤ 5*A.card - 15 := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases he : A.card = 5
    · have h := complete_bound H A
      rw [he] at h
      omega
    have non : ¬ Core H A 6 := fun h => by have := no A h; omega
    unfold Core at non
    push Not at non
    obtain ⟨x,hx,d⟩ := non
    have eq := card_erase_of_mem hx
    have prev := ih (A.erase x).card (by omega) _ (by omega) rfl
    rw [erase_edges H hx]
    omega

/-- Every vertex outside the maximal 6-core misses a core vertex. -/
lemma misses {C : Finset W} (hc : Core H C 6) (mx : ∀ A, Core H A 6 → A.card ≤ C.card)
    (lo : 7 ≤ C.card) (y : W) (hy : y ∉ C) : ∃ x ∈ C, ¬ H.Adj x y := by
  by_contra! ha
  have old : C ⊆ insert y C := subset_insert y C
  have more : Core H (insert y C) 6 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · apply (show 6 ≤ C.card by omega).trans
      exact card_le_card fun w hw => mem_filter.mpr ⟨old hw,(ha w hw).symm⟩
    exact (hc z hz).trans (deg_mono H old _)
  have h := mx _ more
  rw [card_insert_of_notMem hy] at h
  omega

lemma clique_size {C : Finset W} (sat : Saturated H)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) : C.card ≤ 10 := by
  by_contra! big
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (show 11 ≤ C.card by omega)
  let f : Fin 11 → W := fun i => ((equivFinOfCardEq size).symm i).val
  have fi : Function.Injective f :=
    Subtype.val_injective.comp (equivFinOfCardEq size).symm.injective
  have fm (i : Fin 11) : f i ∈ C := sub (Subtype.prop _)
  exact sat.1 11 le_rfl f fi (fun i => cl _ (fm _) _ (fm _)
    (fi.ne ((by decide : ∀ i : Fin 11, i ≠ step i) i)))

/-- If the 6-core has r vertices, the (12-r)-core contains no other vertices. -/
lemma core_limit (sat : Saturated H) (conn : IsTwoConnected H) {C : Finset W}
    (hc : Core H C 6) (mx : ∀ A, Core H A 6 → A.card ≤ C.card)
    (lo : 7 ≤ C.card) (hi : C.card ≤ 10) :
    ∀ B, Core H B (12 - C.card) → B ⊆ C := by
  have cl := joined sat conn hc hc (by decide)
  have high : Core H C (C.card - 1) := by
    intro x hx
    rw [← card_erase_of_mem hx]
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_of_mem_erase hy,
      cl x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
  intro B hb y hy
  by_contra yo
  obtain ⟨x,hx,na⟩ := misses hc mx lo y yo
  exact na (joined sat conn high hb (by omega) x hx y hy (fun e => yo (e ▸ hx)))

lemma peel_to_core {C : Finset W} {k : ℕ} (hc : Core H C (k+1))
    (limit : ∀ B, Core H B (k+1) → B ⊆ C) (A : Finset W) (sub : C ⊆ A) :
    edges H A ≤ edges H C + k * (A.card - C.card) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases eq : A ⊆ C
    · rw [Subset.antisymm eq sub]
      omega
    have h : ¬ Core H A (k+1) := fun h => eq (limit A h)
    unfold Core at h
    push Not at h
    obtain ⟨x,hx,d⟩ := h
    have xo : x ∉ C := fun m => d.not_ge ((hc x m).trans (deg_mono H sub x))
    have sub' : C ⊆ A.erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => xo (e ▸ hy),sub hy⟩
    have ca := card_erase_of_mem hx
    have pos := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    have prev := ih (A.erase x).card (by omega) _ sub' rfl
    have sz := card_le_card sub'
    rw [erase_edges H hx,show n - C.card = ((A.erase x).card - C.card) + 1 by omega,
      Nat.mul_add, Nat.mul_one]
    omega

theorem saturated_bound (hn : 11 ≤ Fintype.card W) (hc : IsTwoConnected H)
    (sat : Saturated H) : edges H univ ≤ 5 * Fintype.card W - 15 := by
  classical
  let sets := (univ : Finset (Finset W)).filter fun A => Core H A 6
  have em : ∅ ∈ sets := mem_filter.mpr ⟨mem_univ _, by simp [Core]⟩
  obtain ⟨C,mem,maxC⟩ := sets.exists_max_image card ⟨_,em⟩
  have core := (mem_filter.mp mem).2
  have mx (A : Finset W) (h : Core H A 6) : A.card ≤ C.card :=
    maxC A (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases zero : C.card = 0
  · have no (A : Finset W) (h : Core H A 6) : A.card = 0 := by have := mx _ h; omega
    simpa only [card_univ] using no_core no univ (by rw [card_univ]; omega)
  have lo : 7 ≤ C.card := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    have p : C.filter (H.Adj x) ⊆ C.erase x :=
      fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
    have h := (core x hx).trans (card_le_card p)
    rw [card_erase_of_mem hx] at h
    omega
  have hi : C.card ≤ 10 := clique_size sat (joined sat hc core core (by decide))
  have limit := core_limit sat hc core mx lo hi
  have lt : C.card ≤ 9 := by
    by_contra! h
    rw [show 12 - C.card = 2 by omega] at limit
    have := card_le_card (limit univ (min_two hn hc))
    rw [card_univ] at this
    omega
  let k := 11 - C.card
  have high : Core H C (k+1) := fun x hx =>
    (show k+1 ≤ 6 by unfold k; omega).trans (core x hx)
  rw [show 12 - C.card = k + 1 by unfold k; omega] at limit
  have edge := peel_to_core high limit univ (subset_univ _)
  have cb := complete_bound H C
  unfold k at edge
  rw [card_univ] at edge
  interval_cases he : C.card <;> omega

theorem circumference_bound (hn : 11 ≤ Fintype.card W) (hc : IsTwoConnected H)
    (hs : Short H) : edges H univ ≤ 5 * Fintype.card W - 15 := by
  classical
  obtain ⟨K,hk,sat⟩ := saturate hs
  have mono : orderedEdgesIn H univ ≤ orderedEdgesIn K univ := by
    exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,hk (mem_filter.mp hp).2⟩
  rw [← double,← double] at mono
  have := saturated_bound hn (two_mono hk hc) sat
  omega

end Kopylov

theorem kopylov11 (G : Graph) [DecidableRel G.Adj] : Kopylov11 G := by
  intro S lo _ hc _ short
  let H : SimpleGraph S := G.comap Subtype.val
  have hs : Kopylov.Short H := by
    intro n hn f fi fa
    exact short n hn ⟨Subtype.val ∘ f,Subtype.val_injective.comp fi, fun i => (f i).prop,fa⟩
  have h := Kopylov.circumference_bound (by simpa : 11 ≤ Fintype.card S) hc hs
  rw [on_all,Fintype.card_coe,← on_image G _ Subtype.val_injective,image_val] at h
  exact h.trans (le_max_right _ _)

end C11Extremal
