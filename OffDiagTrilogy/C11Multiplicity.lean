module

public import OffDiagTrilogy.C11Relabel
public import OffDiagTrilogy.C11MaskRows

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Local
open Cert
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {G : Graph} [DecidableRel G.Adj] {S Q : VS} {f g : Fin 13 → V}
  {x y : V} {r : Row}

/-- Lemma 6, including the case of two equal masks on distinct vertices. -/
theorem large_masks {n : ℕ} {f : Fin n → V} (hn : n = 13 ∨ n = 15)
    (c : Cyc G S f) (no : Shorter G S n) (hx : x ∈ S \ verts f)
    (big : 5 ≤ deg G (verts f) x) (hy : y ∈ S \ verts f) (ne : y ≠ x) :
    deg G (verts f) y ≤ 2 := by
  rcases hn with rfl|rfl
  · exact large_of_check (.inl rfl) check13 c no hx big hy ne
  · exact large_of_check (.inr rfl) check15 c no hx big hy ne

private theorem verified :
    smallCover fours = true ∧ (∀ r ∈ fours, smallCheck tests r = true) ∧
      ∀ t ∈ tests, testCheck t = true := by
  have h := check4
  simp only [fourValid, Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem test_verified {t : Test} (h : t ∈ tests) : testCheck t = true := verified.2.2 t h

private theorem classify (c : Cyc G S f) (no : Shorter G S 13)
    (hx : x ∈ S \ verts f) (sz : deg G (verts f) x = 4) :
    ∃ g : Fin 13 → V, Cyc G S g ∧ verts g = verts f ∧
      ∃ r ∈ fours, r.A.toFinset = mask G g x ∧
        (r.partners.length ≤ 5 ∨ ∃ T : Lab, T.toFinset = mask G f x ∧ straight T = true) := by
  obtain ⟨T,nd,ht,h⟩ := explore_mask c hx no verified.1
  rw [← mask_card c, ← ht, List.toFinset_card_of_nodup nd] at sz
  simp only [sz,bne_self_eq_false,Bool.false_or] at h
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨g,cg,vg,ma⟩ := relabel c (.inl rfl) ht h.2
  exact ⟨g,cg,vg,r,hr,ma,h.1.imp_right (fun st => ⟨T,ht,st⟩)⟩

private theorem partner (c : Cyc G S f) (no : Shorter G S 13)
    (hx : x ∈ S \ verts f) (hr : r ∈ fours) (ma : r.A.toFinset = mask G f x)
    (hy : y ∈ S \ verts f) (ne : y ≠ x) (sz : deg G (verts f) y = 4) :
    ∃ T ∈ r.partners, T.toFinset = mask G f y ∧ T.length = 4 := by
  have h := verified.2.1 _ hr
  simp only [smallCheck,Bool.and_eq_true] at h
  obtain ⟨T,nd,ht,q⟩ := explore_other c no (single hx ma) hy (by simp [ne]) h.1.1.1 h.1.1.2
  rw [← mask_card c, ← ht, List.toFinset_card_of_nodup nd] at sz
  simp only [sz,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at q
  exact ⟨T,q,ht,sz⟩

private theorem straight_congr {T U : Lab} (ht : T.length = 4)
    (he : U.toFinset = T.toFinset) (hu : straight U = true) : straight T = true := by
  have eq : T.contains = U.contains := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, ← List.mem_toFinset,he]
  simp only [straight,hit,Bool.and_eq_true] at hu ⊢
  obtain ⟨p,hp,hf⟩ := List.any_eq_true.mp hu.2
  exact ⟨by simp [ht],List.any_eq_true.mpr ⟨p,hp,by simpa only [fits,fun i => congrFun eq i] using hf⟩⟩

/-- Choose a vertex with at most five partner labels. Prefer any presentation
by one of the last nine rows. In the remaining case every partner is straight. -/
theorem partner_cover (c : Cyc G S f) (no : Shorter G S 13)
    (sub : Q ⊆ S \ verts f) (sz : ∀ x ∈ Q, deg G (verts f) x = 4)
    (ne : Q.Nonempty) :
    ∃ g : Fin 13 → V, Cyc G S g ∧ verts g = verts f ∧ ∃ x ∈ Q,
      ∃ P : List Lab, P.length ≤ 5 ∧ ∀ y ∈ Q.erase x, ∃ T ∈ P, T.toFinset = mask G g y := by
  by_cases low : ∃ g : Fin 13 → V, Cyc G S g ∧ verts g = verts f ∧ ∃ x ∈ Q,
      ∃ r ∈ fours, r.A.toFinset = mask G g x ∧ r.partners.length ≤ 5
  · obtain ⟨g,cg,vg,x,hx,r,hr,ma,small⟩ := low
    refine ⟨g,cg,vg,x,hx,r.partners,small,?_⟩
    rw [← vg] at sub sz
    intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    obtain ⟨T,hT,e,_⟩ := partner cg no (sub hx) hr ma (sub hy) ne (sz y hy)
    exact ⟨T,hT,e⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨g,cg,vg,r,hr,ma,_⟩ := classify c no (sub hx) (sz x hx)
  have h := verified.2.1 _ hr
  simp only [smallCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨g,cg,vg,x,hx,r.partners.filter straight,h.1.2,?_⟩
  rw [← vg] at sub sz
  intro y hy
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  obtain ⟨T,hT,e,st⟩ := partner cg no (sub hx) hr ma (sub hy) ne (sz y hy)
  obtain ⟨k,ck,vk,s,hs,mb,hb⟩ := classify cg no (sub hy) (sz y hy)
  obtain ⟨U,hu,us⟩ := hb.resolve_left fun hs5 =>
    low ⟨k,ck,vk.trans vg,y,hy,s,hs,mb,hs5⟩
  exact ⟨T,List.mem_filter.mpr ⟨hT,straight_congr st (hu.trans e.symm) us⟩,e⟩

theorem three_copies (c : Cyc G S f) (no : Shorter G S 13)
    (sub : Q ⊆ S \ verts f) (sz : ∀ x ∈ Q, deg G (verts f) x = 4)
    (many : 14 ≤ Q.card) :
    ∃ g : Fin 13 → V, Cyc G S g ∧ verts g = verts f ∧
      ∃ t ∈ tests, ∃ L : List V, L.length = 3 ∧ Copies G S g L t.A := by
  obtain ⟨g,cg,vg,x,hx,P,hP,cover⟩ := partner_cover c no sub sz (card_pos.mp (by omega))
  let F (T : Lab) := (Q.erase x).filter (fun v => T.toFinset = mask G g v)
  have hf : ∃ T ∈ P, 3 ≤ (F T).card := by
    by_contra! small
    have inc : Q.erase x ⊆ P.toFinset.biUnion F := by
      intro y hy
      obtain ⟨T,hT,e⟩ := cover y hy
      exact mem_biUnion.mpr ⟨T,List.mem_toFinset.mpr hT,mem_filter.mpr ⟨hy,e⟩⟩
    have le := (card_le_card inc).trans card_biUnion_le
    have ub : ∑ T ∈ P.toFinset, (F T).card ≤ ∑ _ ∈ P.toFinset, 2 :=
      sum_le_sum fun T ht => Nat.le_of_lt_succ (small T (List.mem_toFinset.mp ht))
    rw [sum_const,smul_eq_mul] at ub
    rw [card_erase_of_mem hx] at le
    have := List.toFinset_card_le (l := P)
    omega
  obtain ⟨T,_,hT⟩ := hf
  obtain ⟨D,sd,cd⟩ := exists_subset_card_eq hT
  have dq (y) (hy : y ∈ D) : y ∈ Q := mem_of_mem_erase (mem_filter.mp (sd hy)).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (D.erase u).card by rw [card_erase_of_mem hu]; omega)
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  obtain ⟨k,ck,vk,r,hr,ma,_⟩ := classify c no (sub (dq _ hu)) (sz _ (dq _ hu))
  have eq (y) (hy : y ∈ D) : r.A.toFinset = mask G k y := by
    rw [ma,mask_equiv ck,vk,← vg,← mask_equiv cg]
    exact (mem_filter.mp (sd hu)).2.symm.trans (mem_filter.mp (sd hy)).2
  rw [← vk] at sub sz
  obtain ⟨U,hU,uEq,_⟩ := partner ck no (sub (dq _ hu)) hr ma (sub (dq _ hv)) ne (sz _ (dq _ hv))
  have self : r.partners.any (same r.A) = true := by
    have e := (eq _ hv).trans uEq.symm
    refine List.any_eq_true.mpr ⟨U,hU,?_⟩
    simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
    exact ⟨fun i hi => List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hi),
      fun i hi => List.mem_toFinset.mp (e.symm ▸ List.mem_toFinset.mpr hi)⟩
  have row := verified.2.1 r hr
  simp only [smallCheck,Bool.and_eq_true,self,Bool.not_true,Bool.false_or] at row
  obtain ⟨t,ht,ta⟩ := List.any_eq_true.mp row.2
  have ta := beq_iff_eq.mp ta
  refine ⟨k,ck,vk,t,ht,D.toList,by simpa using cd,D.nodup_toList,?_⟩
  intro z hz
  have hz := mem_toList.mp hz
  rw [ta]
  exact ⟨sub (dq _ hz),eq _ hz⟩

end C11Extremal.Local
