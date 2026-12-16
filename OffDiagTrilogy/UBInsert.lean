module

public import OffDiagTrilogy.UBInsertionCore

@[expose] public section

/-!
# Labelled linear forests on a clique

The construction history records each label at the instant two distinct
components are joined. It supplies every shorter prefix, including the
exact number of subdivisions needed for the forbidden cycle. The endpoint
count is made on the original clique, before restricting the columns.
-/

namespace UniformBridge
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {P W L A : Finset V} {k a : ℕ}

namespace Insertion

variable {F : Finset (Piece V)} {p q : Piece V} {u v x : V}

noncomputable def Piece.ends (p : Piece V) : Finset V := {p.left, p.right}

/-- Orient the selected endpoint first. -/
noncomputable def Piece.orient (p : Piece V) (u : V) : Piece V :=
  if u = p.left then p else ⟨p.right, p.left, p.seq.reverse⟩

noncomputable def Piece.join (p q : Piece V) (u v x : V) : Piece V :=
  ⟨(p.orient u).right, (q.orient v).right,
    (p.orient u).seq.reverse ++ x :: (q.orient v).seq⟩

/-- Spanning linear forest on P, with L the distinct exterior labels.
Each edge joins different components at free ends. Both orientations of
each path are allowed, and all isolated vertices remain represented. -/
inductive LabelledForest (G : SimpleGraph V) (P : Finset V) :
    Finset V → Finset (Piece V) → Prop where
  | empty : LabelledForest G P ∅ (P.image single)
  | join {L : Finset V} {F : Finset (Piece V)} {p q : Piece V} {u v x : V}
      (prev : LabelledForest G P L F)
      (hp : p ∈ F) (hq : q ∈ F) (ne : p ≠ q)
      (hu : u ∈ p.ends) (hv : v ∈ q.ends)
      (fresh : x ∉ L) (ext : x ∉ P) (xu : G.Adj x u) (xv : G.Adj x v) :
      LabelledForest G P (insert x L)
        (insert (p.join q u v x) ((F.erase p).erase q))

private lemma Piece.mem_orient (p : Piece V) (u z : V) :
    z ∈ (p.orient u).seq ↔ z ∈ p.seq := by
  unfold Piece.orient
  split <;> simp

private lemma Good.orient (g : Good G P p) (hu : u ∈ p.ends) :
    Good G P (p.orient u) ∧ (p.orient u).left = u := by
  simp only [Piece.ends, mem_insert, mem_singleton] at hu
  unfold Piece.orient
  split
  · exact ⟨g, by symm; assumption⟩
  · exact ⟨g.reverse, (hu.resolve_left (by assumption)).symm⟩

private lemma Forest.join_step (h : Forest G P (L ∪ P) F)
    (hp : p ∈ F) (hq : q ∈ F) (ne : p ≠ q)
    (hu : u ∈ p.ends) (hv : v ∈ q.ends)
    (fresh : x ∉ L) (ext : x ∉ P) (xu : G.Adj x u) (xv : G.Adj x v) :
    Forest G P (insert x L ∪ P) (insert (p.join q u v x) ((F.erase p).erase q)) ∧
    (insert (p.join q u v x) ((F.erase p).erase q)).card + 1 = F.card ∧
    (p.join q u v x).left ≠ (p.join q u v x).right := by
  obtain ⟨gp, ep⟩ := (h.good p hp).orient hu
  obtain ⟨gq, eq⟩ := (h.good q hq).orient hv
  have nx (b) (hb : b ∈ F) : x ∉ b.seq := fun e =>
    (mem_union.mp ((h.cover x).mpr ⟨b,hb,e⟩)).elim fresh ext
  have sep : ∀ z ∈ (p.orient u).seq, z ∉ (q.orient v).seq := by
    simpa only [Piece.mem_orient] using h.distinct hp hq ne
  have gj : Good G P (p.join q u v x) := gp.subdivide gq sep
    (by simpa only [Piece.mem_orient] using nx p hp)
    (by simpa only [Piece.mem_orient] using nx q hq)
    (ep.symm ▸ xu) (eq.symm ▸ xv)
  obtain ⟨h',n'⟩ := h.merge hp hq ne gj (S := {x})
    (by simp [fresh,ext]) (by simp [Piece.join, Piece.mem_orient, or_comm])
  rw [singleton_union, ← insert_union] at h'
  refine ⟨h', n', ?_⟩
  change (p.orient u).right ≠ (q.orient v).right
  exact fun e => sep _ gp.mem_right (e ▸ gq.mem_right)

/-- The path representation covers each vertex and each label exactly once.
The component count decreases by one at every join. -/
theorem LabelledForest.valid (h : LabelledForest G P L F) :
    Forest G P (L ∪ P) F ∧ F.card + L.card = P.card ∧
      (0 < L.card → ∃ p ∈ F, p.left ≠ p.right) := by
  induction h with
  | empty =>
    rw [empty_union, card_empty, Nat.add_zero]
    exact ⟨initial G P, card_image_of_injective P (fun _ _ e => congrArg Piece.left e),
      by omega⟩
  | join _ hp hq ne hu hv fresh ext xu xv ih =>
    obtain ⟨h',n',d⟩ := ih.1.join_step hp hq ne hu hv fresh ext xu xv
    refine ⟨h', ?_, fun _ => ⟨_, mem_insert_self _ _, d⟩⟩
    rw [card_insert_of_notMem fresh]
    have := ih.2.1
    omega

/-- Retain an initial segment of the insertion history. -/
theorem LabelledForest.prefix (h : LabelledForest G P L F) {n : ℕ} (hn : n ≤ L.card) :
    ∃ L' ⊆ L, L'.card = n ∧ ∃ F', LabelledForest G P L' F' := by
  induction h with
  | empty =>
    rw [card_empty] at hn
    exact ⟨∅, Subset.rfl, by simp [Nat.eq_zero_of_le_zero hn], _, .empty⟩
  | @join L F p q u v x prev hp hq ne hu hv fresh ext xu xv ih =>
    by_cases e : (insert x L).card = n
    · exact ⟨_, Subset.rfl, e, _, prev.join hp hq ne hu hv fresh ext xu xv⟩
    rw [card_insert_of_notMem fresh] at hn e
    obtain ⟨L', sub, count, hist⟩ := ih (by omega)
    exact ⟨L', sub.trans (subset_insert _ _), count, hist⟩

end Insertion

open Insertion

/-- Lemma 4. Only the prefix of length a + 1 is closed into a cycle. -/
theorem forest_edges_le_a (hk : 4 ≤ k) (ha : a ≤ k - 1) (np : P.card + a = 2 * k)
    (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) (ds : Disjoint P W)
    (sub : L ⊆ W) {F : Finset (Piece V)} (h : LabelledForest G P L F) :
    L.card ≤ a := by
  by_contra! big
  obtain ⟨L', ll, len, F', h'⟩ := h.prefix (n := a+1) big
  have hp : 2 ≤ P.card := by omega
  apply noG
  apply h'.valid.1.close cl (hp.trans (by omega))
  rw [card_union_of_disjoint (ds.symm.mono_left (ll.trans sub))]
  omega


namespace Insertion

variable {F : Finset (Piece V)} {p q : Piece V} {z : V}

/-- Each nontrivial component contributes one more end beyond its head. -/
noncomputable def paths (F : Finset (Piece V)) := F.filter (fun p => p.left ≠ p.right)

noncomputable def available (F : Finset (Piece V)) :=
  F.image Piece.left ∪ (paths F).image Piece.right

noncomputable def pairs (F : Finset (Piece V)) := (paths F).image Piece.ends

private lemma mem_available :
    z ∈ available F ↔ ∃ p ∈ F, z ∈ p.ends := by
  constructor
  · intro hz
    rcases mem_union.mp hz with hl | hr
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      exact ⟨p,hp,by simp [Piece.ends]⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      exact ⟨p,(mem_filter.mp hp).1,by simp [Piece.ends]⟩
  · rintro ⟨p,hp,hz⟩
    by_cases e : z = p.left
    · exact mem_union_left _ (mem_image.mpr ⟨p,hp,e.symm⟩)
    have r : z = p.right := by simpa [Piece.ends,e] using hz
    have path : p ∈ paths F := mem_filter.mpr ⟨hp,fun h => e (r.trans h.symm)⟩
    exact mem_union_right _ (mem_image.mpr ⟨p,path,r.symm⟩)

private lemma Good.end_mem (g : Good G P p) (hz : z ∈ p.ends) : z ∈ p.seq := by
  simp only [Piece.ends,mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact g.mem_left
  · exact g.mem_right

private lemma Forest.ends_unique (h : Forest G P L F) (hp : p ∈ F) (hq : q ∈ F)
    (zp : z ∈ p.ends) (zq : z ∈ q.ends) : p = q :=
  h.sep p hp q hq z ((h.good p hp).end_mem zp) ((h.good q hq).end_mem zq)

private lemma Forest.available_sub (h : Forest G P L F) : available F ⊆ P := by
  intro z hz
  obtain ⟨p,hp,hz⟩ := mem_available.mp hz
  simp only [Piece.ends,mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact (h.good p hp).left
  · exact (h.good p hp).right

private lemma Forest.available_card (h : Forest G P L F) :
    (available F).card = F.card + (paths F).card := by
  have ds : Disjoint (F.image Piece.left) ((paths F).image Piece.right) := by
    apply Finset.disjoint_left.mpr
    intro z hl hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    obtain ⟨q,hq,e⟩ := mem_image.mp hr
    obtain ⟨hq,d⟩ := mem_filter.mp hq
    have eq := h.ends_unique (z := p.left) hp hq (by simp [Piece.ends])
      (by simp [Piece.ends,e])
    subst q
    exact d e.symm
  have inj : Set.InjOn (@Piece.right V) (paths F : Set (Piece V)) := by
    intro p hp q hq e
    exact h.ends_unique (z := p.right) (mem_filter.mp hp).1 (mem_filter.mp hq).1
      (by simp [Piece.ends]) (by simp [Piece.ends,e])
  rw [available, card_union_of_disjoint ds, h.heads, card_image_of_injOn inj]

private lemma Forest.pairs_card (h : Forest G P L F) :
    (pairs F).card = (paths F).card := by
  apply card_image_of_injOn
  intro p hp q hq e
  exact h.ends_unique (z := p.left) (mem_filter.mp hp).1 (mem_filter.mp hq).1
    (by simp [Piece.ends]) (by rw [← e]; simp [Piece.ends])

private lemma Forest.pairs_disjoint (h : Forest G P L F) :
    ∀ D ∈ pairs F, ∀ E ∈ pairs F, D ≠ E → Disjoint D E := by
  intro D hd E he ne
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp he
  apply Finset.disjoint_left.mpr
  intro z zp zq
  exact ne (congrArg Piece.ends
    (h.ends_unique (mem_filter.mp hp).1 (mem_filter.mp hq).1 zp zq))

private lemma pairs_spec : ∀ D ∈ pairs F, D ⊆ available F ∧ D.card = 2 := by
  intro D hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨hf,ne⟩ := mem_filter.mp hp
  exact ⟨fun _ hz => mem_available.mpr ⟨p,hf,hz⟩, card_pair ne⟩

/-- The unused label cannot meet two components at free ends. -/
private lemma LabelledForest.row (h : LabelledForest G P L F)
    (ds : Disjoint P W) (sub : L ⊆ W)
    (maximal : ∀ L' ⊆ W, ∀ F', LabelledForest G P L' F' → L'.card ≤ L.card)
    {x : V} (hx : x ∈ W \ L) :
    ((available F).filter (G.Adj x)).card ≤ 1 ∨ (available F).filter (G.Adj x) ∈ pairs F := by
  let N := (available F).filter (G.Adj x)
  change N.card ≤ 1 ∨ N ∈ pairs F
  by_cases small : N.card ≤ 1
  · exact .inl small
  right
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨au,xu⟩ := mem_filter.mp hu
  obtain ⟨p,hp,up⟩ := mem_available.mp au
  have contained : N ⊆ p.ends := by
    intro v hv
    obtain ⟨av,xv⟩ := mem_filter.mp hv
    obtain ⟨q,hq,vq⟩ := mem_available.mp av
    by_cases eq : p = q
    · exact eq ▸ vq
    obtain ⟨xw,fresh⟩ := mem_sdiff.mp hx
    have h' := h.join hp hq eq up vq fresh (disjoint_right.mp ds xw) xu xv
    have bad := maximal _ (insert_subset xw sub) _ h'
    rw [card_insert_of_notMem fresh] at bad
    omega
  have size := card_le_card contained
  have ne : p.left ≠ p.right := by
    intro e
    simp [Piece.ends,e] at size
    exact small size
  have two : p.ends.card = 2 := card_pair ne
  exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,ne⟩,
    (eq_of_subset_of_card_le contained (by omega)).symm⟩

private lemma choose_maximum (G : SimpleGraph V) (P W : Finset V) :
    ∃ L ⊆ W, ∃ F, LabelledForest G P L F ∧
      ∀ L' ⊆ W, ∀ F', LabelledForest G P L' F' → L'.card ≤ L.card := by
  let B := W.powerset.filter (fun L => ∃ F, LabelledForest G P L F)
  have empty : ∅ ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), _, .empty⟩
  obtain ⟨L,hL,large⟩ := B.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨lw,F,h⟩ := mem_filter.mp hL
  exact ⟨L,mem_powerset.mp lw,F,h, fun L' sub F' hist =>
    large L' (mem_filter.mpr ⟨mem_powerset.mpr sub,F',hist⟩)⟩

end Insertion

/-- Before any column deletion, there is one pair for every nontrivial
component. The final witness identifies the actual maximizing forest. -/
theorem maximal_forest_endpoints (hk : 4 ≤ k) (ha : a ≤ k - 1)
    (np : P.card + a = 2 * k) (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) (ds : Disjoint P W) :
    ∃ L I : Finset V, ∃ T₀ : Finset (Finset V),
      L ⊆ W ∧ I ⊆ P ∧ L.card ≤ a ∧ I.card + T₀.card = L.card ∧
      (0 < L.card → 0 < T₀.card) ∧
      (∀ D ∈ T₀, D ⊆ P \ I ∧ D.card = 2) ∧
      (∀ D ∈ T₀, ∀ E ∈ T₀, D ≠ E → Disjoint D E) ∧
      (∀ x ∈ W \ L, ((P \ I).filter (G.Adj x)).card ≤ 1 ∨ (P \ I).filter (G.Adj x) ∈ T₀) ∧
      ∃ F, LabelledForest G P L F ∧ I = P \ available F ∧ T₀ = pairs F ∧
        T₀.card = (paths F).card ∧
        ∀ L' ⊆ W, ∀ F', LabelledForest G P L' F' → L'.card ≤ L.card := by
  obtain ⟨L,sub,F,h,maximal⟩ := choose_maximum G P W
  obtain ⟨hf,count,pos⟩ := h.valid
  have avail := hf.available_sub
  refine ⟨L, P \ available F, pairs F, sub, sdiff_subset,
    forest_edges_le_a hk ha np noG cl ds sub h, ?_, ?_, ?_, hf.pairs_disjoint, ?_,
    F,h,rfl,rfl,hf.pairs_card,maximal⟩
  · have size := card_sdiff_add_card_eq_card avail
    rw [hf.available_card] at size
    rw [hf.pairs_card]
    omega
  · intro nz
    obtain ⟨p,hp,ne⟩ := pos nz
    rw [hf.pairs_card]
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,ne⟩⟩
  · rw [Finset.sdiff_sdiff_eq_self avail]
    exact pairs_spec
  · rw [Finset.sdiff_sdiff_eq_self avail]
    exact fun _ hx => h.row ds sub maximal hx

/-- Width with the actual column loss and, separately, its one-column upper bound.
The internal count depends on the original paths, including paths losing an end. -/
theorem forest_trim_width {I : Finset V} {t₀ : ℕ} (sub : A ⊆ P)
    (near : P.card ≤ A.card + 1) (count : I.card + t₀ = L.card) :
    P.card - (L.card - t₀) - (P.card - A.card) ≤ (A \ I).card ∧
    P.card ≤ (A \ I).card + (L.card - t₀) + 1 := by
  have := le_card_sdiff I A
  have := card_le_card sub
  omega

/-- Delete exactly the pairs which have lost at least one column. -/
private lemma trim_row {B C : Finset V} {T₀ : Finset (Finset V)} {x : V}
    (sub : B ⊆ C) (two : ∀ D ∈ T₀, D.card = 2)
    (row : (C.filter (G.Adj x)).card ≤ 1 ∨ C.filter (G.Adj x) ∈ T₀) :
    (B.filter (G.Adj x)).card ≤ 1 ∨ B.filter (G.Adj x) ∈ T₀.filter (fun D => D ⊆ B) := by
  have inc : B.filter (G.Adj x) ⊆ C.filter (G.Adj x) := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨sub hz,e⟩
  by_cases small : (B.filter (G.Adj x)).card ≤ 1
  · exact .inl small
  have mem := row.resolve_left (fun h => small ((card_le_card inc).trans h))
  have size := two _ mem
  have eq := eq_of_subset_of_card_le inc (by omega)
  exact .inr (mem_filter.mpr ⟨eq ▸ mem, filter_subset _ _⟩)

/-- Trim a maximum forest on the original clique. The count t₀ and the
surviving list T enter separately in the width and row bounds. -/
theorem maximal_forest_trim_with_width (hk : 4 ≤ k) (ha : a ≤ k - 1)
    (np : P.card + a = 2 * k) (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) (ds : Disjoint P W)
    (sub : A ⊆ P) (near : P.card ≤ A.card + 1) :
    ∃ L I : Finset V, ∃ t₀ : ℕ, ∃ T : Finset (Finset V),
      L ⊆ W ∧ I ⊆ P ∧ L.card ≤ a ∧ I.card + t₀ = L.card ∧
      (0 < L.card → 0 < t₀) ∧ T.card ≤ t₀ ∧
      (∀ D ∈ T, D ⊆ A \ I ∧ D.card = 2) ∧
      (∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E) ∧
      (∀ x ∈ W \ L, ((A \ I).filter (G.Adj x)).card ≤ 1 ∨ (A \ I).filter (G.Adj x) ∈ T) ∧
      P.card - (L.card - t₀) - (P.card - A.card) ≤ (A \ I).card ∧
      P.card ≤ (A \ I).card + (L.card - t₀) + 1 := by
  obtain ⟨L,I,T₀,lw,ip,le,count,pos,spec,dis,row,_⟩ :=
    maximal_forest_endpoints hk ha np noG cl ds
  let T := T₀.filter (fun D => D ⊆ A \ I)
  have inc : T ⊆ T₀ := filter_subset _ _
  refine ⟨L,I,T₀.card,T,lw,ip,le,count,pos,card_le_card inc,?_,?_,?_,
    forest_trim_width sub near count⟩
  · exact fun D hd => ⟨(mem_filter.mp hd).2,(spec D (inc hd)).2⟩
  · exact fun D hd E he => dis D (inc hd) E (inc he)
  · exact fun x hx => trim_row (Finset.sdiff_subset_sdiff_left I sub)
      (fun D hd => (spec D hd).2) (row x hx)

/-- The row and pair data for alternating paths, after restricting to A. -/
theorem maximal_forest_trim (hk : 4 ≤ k) (ha : a ≤ k - 1)
    (np : P.card + a = 2 * k) (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) (ds : Disjoint P W)
    (sub : A ⊆ P) (near : P.card ≤ A.card + 1) :
    ∃ L I : Finset V, ∃ t₀ : ℕ, ∃ T : Finset (Finset V),
      L ⊆ W ∧ I ⊆ P ∧ L.card ≤ a ∧ I.card + t₀ = L.card ∧
      (0 < L.card → 0 < t₀) ∧ T.card ≤ t₀ ∧
      (∀ D ∈ T, D ⊆ A \ I ∧ D.card = 2) ∧
      (∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E) ∧
      (∀ x ∈ W \ L, ((A \ I).filter (G.Adj x)).card ≤ 1 ∨ (A \ I).filter (G.Adj x) ∈ T) := by
  obtain ⟨L,I,t₀,T,lw,ip,le,count,pos,bound,spec,dis,row,_⟩ :=
    maximal_forest_trim_with_width hk ha np noG cl ds sub near
  exact ⟨L,I,t₀,T,lw,ip,le,count,pos,bound,spec,dis,row⟩


end UniformBridge
