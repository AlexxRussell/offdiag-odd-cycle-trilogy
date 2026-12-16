module

public import OffDiagTrilogy.ABBase

@[expose] public section

/-! The insertion argument at order seven. The public common-neighborhood
theorem starts at k = 4. Here the same endpoint count uses only the
minimum size of the clique and the number of rows to insert. -/

open UniformBridge.Insertion C11Stability.CorePath
open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

namespace Seven

variable {V : Type} {G : SimpleGraph V} {L U T S P W : Finset V}
  {F : Finset (Piece V)} {p q : Piece V}

private lemma step (h : Forest G L T F) (hp : p ∈ F) (hq : q ∈ F)
    (ne : p ≠ q) {x a : V} (fresh : x ∉ T)
    (xp : G.Adj x p.left) (xq : G.Adj x q.left)
    (old : ∀ b ∈ F, b ≠ p → b ≠ q → b.left ≠ a) :
    ∃ F', Forest G L (insert x T) F' ∧ F'.card + 1 = F.card ∧
      ∀ b ∈ F', b.left ≠ a := by
  have aux (r s) (hr : r ∈ F) (hs : s ∈ F) (rs : r ≠ s)
      (xr : G.Adj x r.left) (xs : G.Adj x s.left) (ra : r.right ≠ a)
      (keep : ∀ b ∈ F, b ≠ r → b ≠ s → b.left ≠ a) :
      ∃ F', Forest G L (insert x T) F' ∧ F'.card + 1 = F.card ∧
        ∀ b ∈ F', b.left ≠ a := by
    have gr := h.good r hr
    have gs := h.good s hs
    have nx (b) (hb : b ∈ F) : x ∉ b.seq := fun e => fresh ((h.cover x).mpr ⟨b,hb,e⟩)
    have gw := gr.subdivide gs (h.distinct hr hs rs) (nx r hr) (nx s hs) xr xs
    obtain ⟨h',n'⟩ := h.merge hr hs rs gw (S := {x})
      (by simp [fresh]) (by simp [or_comm])
    rw [singleton_union] at h'
    refine ⟨_,h',n',?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ra
    · obtain ⟨bs,hb⟩ := mem_erase.mp hb
      obtain ⟨br,bf⟩ := mem_erase.mp hb
      exact keep b bf br bs
  by_cases pa : p.right = a
  · have qa : q.right ≠ a := fun qa =>
      h.distinct hp hq ne p.right (h.good p hp).mem_right
        ((pa.trans qa.symm) ▸ (h.good q hq).mem_right)
    exact aux q p hq hp ne.symm xq xp qa (fun b hb bq bp => old b hb bp bq)
  exact aux p q hp hq ne xp xq pa old

private lemma firstStep {x a b : V} (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) (hx : x ∉ L) :
    ∃ F, Forest G L (insert x L) F ∧ F.card + 1 = L.card ∧
      ∀ p ∈ F, p.left ≠ a := by
  have h := initial G L
  have nl : (L.image single).card = L.card :=
    card_image_of_injective L (fun _ _ e => congrArg Piece.left e)
  obtain ⟨F,hF,nF,hd⟩ := step h (mem_image_of_mem single ha) (mem_image_of_mem single hb)
    (fun e => ab (congrArg Piece.left e)) (a := a) hx xa xb (by
      intro c hc ca _ e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
      exact ca (congrArg single e))
  exact ⟨F,hF,nF.trans nl,hd⟩

private lemma left_subset (h : Forest G L T F) : F.image Piece.left ⊆ L := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (h.good p hp).left

private lemma extendRows (h : Forest G L T F) {a x : V} (hx : x ∉ T)
    (old : ∀ p ∈ F, p.left ≠ a) (adj : ∀ z ∈ S, G.Adj x z)
    (size : (F.image Piece.left ∪ S).card + 2 ≤ F.card + S.card) :
    ∃ F', Forest G L (insert x T) F' ∧ F'.card + 1 = F.card ∧
      ∀ p ∈ F', p.left ≠ a := by
  have count := card_union_add_card_inter (F.image Piece.left) S
  rw [h.heads] at count
  have two : 2 ≤ (F.image Piece.left ∩ S).card := by omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp two
  obtain ⟨hu,su⟩ := mem_inter.mp hu
  obtain ⟨hv,sv⟩ := mem_inter.mp hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  exact step h hp hq (fun e => uv (congrArg Piece.left e)) hx
    (adj _ su) (adj _ sv) (fun p hp _ _ => old p hp)

/-- This count starts with one edge, already containing the marked vertex.
At stage j ≥ 1 there are |L| - j recorded endpoints. In particular there
are at most j - 1 degree-two vertices since the other end of any nontrivial
component is also available. -/
private lemma middle {x a b : V} {r : ℕ} {W : Finset V}
    (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) (hx : x ∉ L)
    (ds : Disjoint W (insert x L)) (nw : W.card + 2 ≤ r)
    (deg : ∀ z ∈ W, r ≤ (L.filter (G.Adj z)).card) :
    ∃ F, Forest G L (W ∪ insert x L) F ∧ F.card + W.card + 1 = L.card ∧
      ∀ p ∈ F, p.left ≠ a := by
  induction W using Finset.induction_on with
  | empty => simpa using firstStep ha hb ab xa xb hx
  | @insert z W hz ih =>
    rw [card_insert_of_notMem hz] at nw ⊢
    rw [disjoint_insert_left] at ds
    obtain ⟨F,h,n,old⟩ := ih ds.2 (by omega) (fun t ht => deg t (mem_insert_of_mem ht))
    have fresh : z ∉ W ∪ insert x L := fun hz' => (mem_union.mp hz').elim hz ds.1
    have sz := card_le_card (union_subset (left_subset h) (filter_subset (G.Adj z) L))
    have dz := deg z (mem_insert_self _ _)
    obtain ⟨F',h',n',old'⟩ := extendRows (S := L.filter (G.Adj z)) h fresh old
      (fun _ ht => (mem_filter.mp ht).2) (by omega)
    rw [insert_union]
    exact ⟨F',h',by omega,old'⟩

/-- The first vertex sees only the prescribed r-set of the last vertex.
Otherwise mark a neighbor outside that set. At the last turn, all heads
and the prescribed set lie in L minus the mark, gaining exactly the missing
unit in the count. -/
private lemma force {r m : ℕ} (hm : 2 ≤ m) (no : ¬ cycleGraph m ⊑ G)
    (cl : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → G.Adj u v)
    (ds : Disjoint L U) (hr : 2 ≤ r) (nl : L.card + r = m) (nu : r ≤ U.card)
    (deg : ∀ z ∈ U, r ≤ (L.filter (G.Adj z)).card)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y)
    (sy : S ⊆ L.filter (G.Adj y)) (ns : S.card = r) :
    L.filter (G.Adj x) = S := by
  apply eq_of_subset_of_card_le _ (ns ▸ deg x hx)
  intro a ha
  by_contra miss
  obtain ⟨la,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,ba⟩ := pickOne (hr.trans (deg x hx)) a
  obtain ⟨lb,xb⟩ := mem_filter.mp hb
  have nx := disjoint_right.mp ds hx
  have ny := disjoint_right.mp ds hy
  obtain ⟨W,sub,nw⟩ := exists_subset_card_eq
    (show r - 2 ≤ ((U.erase x).erase y).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩), card_erase_of_mem hx]
      omega)
  have wu : W ⊆ U := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have dis : Disjoint W (insert x L) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases mem_insert.mp hz' with e | h
    · exact (mem_erase.mp (mem_erase.mp (sub hz)).2).1 e
    · exact disjoint_left.mp ds h (wu hz)
  obtain ⟨F,h,n,old⟩ := middle la lb ba.symm xa xb nx dis
    (r := r) (by omega) (fun z hz => deg z (wu hz))
  have fresh : y ∉ W ∪ insert x L := by
    have yw : y ∉ W := fun e => (mem_erase.mp (sub e)).1 rfl
    simp [yw,xy.symm,ny]
  have small : F.image Piece.left ∪ S ⊆ L.erase a := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨old p hp,(h.good p hp).left⟩
    · exact mem_erase.mpr ⟨fun e => miss (e ▸ hz), (mem_filter.mp (sy hz)).1⟩
  have bound := card_le_card small
  rw [card_erase_of_mem la] at bound
  obtain ⟨F',h',_,_⟩ := extendRows (S := S) h fresh old
    (fun z hz => (mem_filter.mp (sy hz)).2) (by omega)
  apply no
  apply h'.close cl hm
  rw [card_insert_of_notMem fresh, card_union_of_disjoint dis, card_insert_of_notMem nx]
  omega

theorem common {r : ℕ} (np : P.card + r = 7) (no : ¬ cycleGraph 7 ⊑ G)
    (cl : IsCliqueSet G P) (ds : Disjoint P W) (hr : 2 ≤ r) (nw : r ≤ W.card)
    (deg : ∀ x ∈ W, r ≤ (P.filter (G.Adj x)).card) :
    ∃ S ⊆ P, S.card = r ∧ ∀ x ∈ W, P.filter (G.Adj x) = S := by
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (hr.trans nw)
  obtain ⟨S,sy,ns⟩ := exists_subset_card_eq (deg y hy)
  have eq {z t : V} := force (S := S) (x := z) (y := t)
    (by decide) no cl ds hr np nw deg
  refine ⟨S,sy.trans (filter_subset _ _),ns,?_⟩
  intro z hz
  by_cases zy : z = y
  · subst z
    exact eq hy hx xy.symm (eq hx hy xy sy ns).symm.subset ns
  exact eq hz hy zy sy ns

lemma full (np : P.card = 6) (no : ¬ cycleGraph 7 ⊑ G)
    (cl : IsCliqueSet G P) (ds : Disjoint P W) (x) (hx : x ∈ W) :
    (P.filter (G.Adj x)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨up,xu⟩ := mem_filter.mp hu
  obtain ⟨vp,xv⟩ := mem_filter.mp hv
  by_contra ne
  have path := clique_segment (n := 6) (by decide) np.ge cl up vp ne
  exact no ((path.prepend (disjoint_right.mp ds hx) xu).close (by decide) xv.symm)

/-- For a five-clique, lose a single row or a single column. In the
second case all rows with two green neighbors have exactly the same pair. -/
lemma five (np : P.card = 5) (no : ¬ cycleGraph 7 ⊑ G)
    (cl : IsCliqueSet G P) (ds : Disjoint P W) :
    ∃ D ⊆ P, ∃ L ⊆ W, 4 ≤ D.card ∧ L.card ≤ 1 ∧ 5 ≤ D.card + 1 - L.card ∧
      ∀ x ∈ W \ L, (D.filter (G.Adj x)).card ≤ 1 := by
  let H := heavy G P W
  by_cases h : H.card ≤ 1
  · refine ⟨P,Subset.rfl,H,heavy_sub _ _ _,by omega,h,by omega,fun _ hx => light hx⟩
  obtain ⟨S,sp,ns,eq⟩ := common (r := 2) (by omega) no cl
    (ds.mono_right (show H ⊆ W from heavy_sub _ _ _)) (by decide) (by omega)
      (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have card : (P.erase z).card = 4 := by rw [card_erase_of_mem (sp hz),np]
  refine ⟨P.erase z,erase_subset _ _,∅,empty_subset _,by omega,by simp,by simp [card],?_⟩
  intro x hx
  have le := card_le_card (filter_subset_filter (G.Adj x) (erase_subset z P))
  by_cases high : 2 ≤ (P.filter (G.Adj x)).card
  · have e := eq x (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,high⟩)
    rw [filter_erase, e, card_erase_of_mem hz, ns]
  omega

end Seven

end OffDiagOdd.Bridge
