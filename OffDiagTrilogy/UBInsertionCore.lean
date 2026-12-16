module

public import OffDiagTrilogy.UniversalStability3k1

@[expose] public section

namespace UniformBridge
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {L U : Finset V}

/-! Clique insertion. Each component of the linear forest is recorded as a
list, already subdivided by the exterior vertices assigned to its edges.
A singleton is an isolated vertex. Orienting the components lets us count
one available endpoint per component, even in the equality case. -/
namespace Insertion

structure Piece (V : Type) where
  left : V
  right : V
  seq : List V

structure Good (G : SimpleGraph V) (L : Finset V) (p : Piece V) : Prop where
  left : p.left ∈ L
  right : p.right ∈ L
  first : p.seq.head? = some p.left
  last : p.seq.getLast? = some p.right
  simple : p.seq.Nodup
  chain : p.seq.IsChain G.Adj

structure Forest (G : SimpleGraph V) (L T : Finset V)
    (F : Finset (Piece V)) : Prop where
  good : ∀ p ∈ F, Good G L p
  sep : ∀ p ∈ F, ∀ q ∈ F, ∀ z ∈ p.seq, z ∈ q.seq → p = q
  cover : ∀ z, z ∈ T ↔ ∃ p ∈ F, z ∈ p.seq

variable {T S : Finset V} {F : Finset (Piece V)} {p q : Piece V}

private lemma another {α : Type} {B : Finset α} (h : 2 ≤ B.card) (a : α) :
    ∃ b ∈ B, b ≠ a := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (B.erase a).card by
    have := pred_card_le_card_erase (s := B) (a := a)
    omega)
  exact ⟨b, mem_of_mem_erase hb, (mem_erase.mp hb).1⟩

lemma Good.mem_left (g : Good G L p) : p.left ∈ p.seq := by
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.mp g.first
  simp [e]

lemma Good.mem_right (g : Good G L p) : p.right ∈ p.seq := by
  obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp g.last
  simp [e]

lemma Good.reverse (g : Good G L p) :
    Good G L ⟨p.right, p.left, p.seq.reverse⟩ := by
  refine ⟨g.right, g.left, by simp [g.last], by simp [g.first], by simp [g.simple], ?_⟩
  exact List.isChain_reverse.mpr (g.chain.imp fun _ _ h => h.symm)

private lemma Good.concat (gp : Good G L p) (gq : Good G L q)
    (sep : ∀ z ∈ p.seq, z ∉ q.seq) (adj : G.Adj p.right q.left) :
    Good G L ⟨p.left, q.right, p.seq ++ q.seq⟩ := by
  refine ⟨gp.left, gq.right, by simp [gp.first], by simp [gq.last], ?_, ?_⟩
  · exact List.nodup_append.mpr
      ⟨gp.simple, gq.simple, fun u hu v hv e => sep u hu (e ▸ hv)⟩
  · exact gp.chain.append gq.chain (by simp [gp.last, gq.first, adj])

lemma Good.subdivide {x : V} (gp : Good G L p) (gq : Good G L q)
    (sep : ∀ z ∈ p.seq, z ∉ q.seq) (xp : x ∉ p.seq) (xq : x ∉ q.seq)
    (ep : G.Adj x p.left) (eq : G.Adj x q.left) :
    Good G L ⟨p.right, q.right, p.seq.reverse ++ x :: q.seq⟩ := by
  refine ⟨gp.right, gq.right, by simp [gp.last], ?_, ?_, ?_⟩
  · have h : (x :: q.seq).getLast? = some q.right := by
      change ([x] ++ q.seq).getLast? = some q.right
      rw [List.getLast?_append, gq.last]
      rfl
    change (p.seq.reverse ++ x :: q.seq).getLast? = some q.right
    rw [List.getLast?_append, h]
    rfl
  · refine List.nodup_append.mpr ⟨by simp [gp.simple], List.nodup_cons.mpr ⟨xq,gq.simple⟩, ?_⟩
    intro u hu v hv e
    subst v
    rw [List.mem_reverse] at hu
    rcases List.mem_cons.mp hv with rfl | hv
    · exact xp hu
    exact sep u hu hv
  · apply gp.reverse.chain.append
    · exact List.isChain_cons.mpr ⟨by simp [gq.first,eq], gq.chain⟩
    · simp [gp.first,ep.symm]

private lemma Good.close (g : Good G L p)
    (cl : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → G.Adj u v)
    {n : ℕ} (hn : 2 ≤ n) (len : p.seq.length = n) : cycleGraph n ⊑ G := by
  have ne : p.seq ≠ [] := by intro h; simp [h] at len; omega
  let f (i : ℕ) := if hi : i < p.seq.length then p.seq[i] else p.left
  have atIdx (i : ℕ) (hi : i < n) : f i = p.seq[i]'(by omega) := dif_pos (by omega)
  have inj (i j : ℕ) (hi : i < n) (hj : j < n) (h : f i = f j) : i = j := by
    rw [atIdx i hi, atIdx j hj] at h
    exact congrArg (@Fin.val p.seq.length) (List.nodup_iff_injective_get.mp g.simple
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h)
  have hl : f 0 = p.left := by
    rw [atIdx 0 (by omega)]
    have h := g.first
    rw [List.head?_eq_some_head ne, List.head_eq_getElem] at h
    exact Option.some.inj h
  have hr : f (n-1) = p.right := by
    rw [atIdx _ (by omega)]
    have h := g.last
    rw [List.getLast?_eq_some_getLast ne, List.getLast_eq_getElem] at h
    subst n
    exact Option.some.inj h
  apply C11Stability.cycle_nat hn f inj
  · intro i hi
    rw [atIdx _ (by omega), atIdx _ hi]
    exact List.isChain_iff_getElem.mp g.chain i (by omega)
  · exact cl _ (hr ▸ g.right) _ (hl ▸ g.left)
      (fun eq => by have := inj _ _ (by omega) (by omega) eq; omega)

lemma Forest.distinct (h : Forest G L T F) (hp : p ∈ F) (hq : q ∈ F)
    (ne : p ≠ q) : ∀ z ∈ p.seq, z ∉ q.seq :=
  fun z hzp hzq => ne (h.sep p hp q hq z hzp hzq)

/-- Replacing two paths by one merged path preserves vertex disjointness,
and decreases the number of components by one. -/
lemma Forest.merge (h : Forest G L T F)
    (hp : p ∈ F) (hq : q ∈ F) (ne : p ≠ q) {w : Piece V}
    (gw : Good G L w) (ds : Disjoint S T)
    (cov : ∀ z, z ∈ w.seq ↔ z ∈ p.seq ∨ z ∈ q.seq ∨ z ∈ S) :
    Forest G L (S ∪ T) (insert w ((F.erase p).erase q)) ∧
      (insert w ((F.erase p).erase q)).card + 1 = F.card := by
  let A := (F.erase p).erase q
  have mem (b : Piece V) : b ∈ A ↔ b ∈ F ∧ b ≠ p ∧ b ≠ q := by
    simp only [A, mem_erase]
    tauto
  have dis (b) (hb : b ∈ A) (z) (hz : z ∈ b.seq) (hz' : z ∈ w.seq) : False := by
    obtain ⟨bf,bp,bq⟩ := (mem b).mp hb
    rcases (cov z).mp hz' with hzp | hzq | hzs
    · exact bp (h.sep b bf p hp z hz hzp)
    · exact bq (h.sep b bf q hq z hz hzq)
    · exact disjoint_left.mp ds hzs ((h.cover z).mpr ⟨b,bf,hz⟩)
  have nw : w ∉ A := fun hw => dis w hw w.left gw.mem_left gw.mem_left
  refine ⟨⟨?_,?_,?_⟩, ?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | ha
    · exact gw
    · exact h.good b ((mem b).mp ha).1
  · intro b hb c hc z zb zc
    rcases mem_insert.mp hb with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc'
    · rfl
    · exact (dis _ hc' z zc zb).elim
    · exact (dis _ ha z zb zc).elim
    · exact h.sep b ((mem b).mp ha).1 c ((mem c).mp hc').1 z zb zc
  · intro z
    rw [mem_union, h.cover]
    constructor
    · rintro (hS | ⟨b,bf,hb⟩)
      · exact ⟨w, mem_insert_self _ _, (cov z).mpr (.inr (.inr hS))⟩
      by_cases bp : b = p
      · subst b
        exact ⟨w, mem_insert_self _ _, (cov z).mpr (.inl hb)⟩
      by_cases bq : b = q
      · subst b
        exact ⟨w, mem_insert_self _ _, (cov z).mpr (.inr (.inl hb))⟩
      exact ⟨b, mem_insert_of_mem ((mem b).mpr ⟨bf,bp,bq⟩), hb⟩
    · rintro ⟨b,hb,hz⟩
      rcases mem_insert.mp hb with rfl | ha
      · rcases (cov z).mp hz with hzp | hzq | hS
        · exact .inr ⟨p,hp,hzp⟩
        · exact .inr ⟨q,hq,hzq⟩
        · exact .inl hS
      · exact .inr ⟨b,((mem b).mp ha).1,hz⟩
  · rw [card_insert_of_notMem nw]
    have cp := card_erase_add_one hp
    have cq := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hq⟩)
    unfold A
    omega

/-- Close a forest on exactly the requested number of vertices. Merging along edges of the
clique also takes care of isolated vertices, including the last one. -/
lemma Forest.close (h : Forest G L T F) {m : ℕ}
    (cl : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → G.Adj u v)
    (hm : 2 ≤ m) (nt : T.card = m) : cycleGraph m ⊑ G := by
  induction nf : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨p,hp,_⟩ := (h.cover v).mp hv
    by_cases many : 2 ≤ F.card
    · obtain ⟨q,hq,ne⟩ := another many p
      have gp := h.good p hp
      have gq := h.good q hq
      have sep := h.distinct hp hq ne.symm
      have adj := cl p.right gp.right q.left gq.left
        (fun e => sep p.right gp.mem_right (e ▸ gq.mem_left))
      obtain ⟨h',n'⟩ := h.merge hp hq ne.symm (gp.concat gq sep adj)
        (S := ∅) (by simp) (by simp)
      rw [empty_union] at h'
      exact ih _ (lt_of_lt_of_eq (Nat.lt_succ_self _) (n'.trans nf)) h' rfl
    · have one : p.seq.toFinset = T := by
        ext z
        rw [List.mem_toFinset, h.cover]
        refine ⟨fun hz => ⟨p,hp,hz⟩, ?_⟩
        rintro ⟨q,hq,hz⟩
        have e := card_le_one.mp (show F.card ≤ 1 by omega) q hq p hp
        exact e ▸ hz
      have gp := h.good p hp
      apply gp.close cl hm
      rw [← List.toFinset_card_of_nodup gp.simple, one, nt]

def single (x : V) : Piece V := ⟨x,x,[x]⟩

lemma initial (G : SimpleGraph V) (L : Finset V) :
    Forest G L L (L.image single) := by
  constructor
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact ⟨hx,hx,rfl,rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  · intro p hp q hq z zp zq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    simp [single] at zp zq
    rw [← zp, ← zq]
  · intro z
    simp [single]

lemma Forest.heads (h : Forest G L T F) : (F.image Piece.left).card = F.card :=
  card_image_of_injOn (by
    intro p hp q hq e
    exact h.sep p hp q hq p.left (h.good p hp).mem_left (e ▸ (h.good q hq).mem_left))

private lemma Forest.step (h : Forest G L T F) (hp : p ∈ F) (hq : q ∈ F)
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
  obtain ⟨F,hF,nF,hd⟩ := h.step (mem_image_of_mem single ha) (mem_image_of_mem single hb)
    (fun e => ab (congrArg Piece.left e)) (a := a) hx xa xb (by
      intro c hc ca _ e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
      exact ca (congrArg single e))
  exact ⟨F,hF,nF.trans nl,hd⟩

private lemma Forest.left_subset (h : Forest G L T F) : F.image Piece.left ⊆ L := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (h.good p hp).left

private lemma Forest.extend (h : Forest G L T F) {a x : V} (hx : x ∉ T)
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
  exact h.step hp hq (fun e => uv (congrArg Piece.left e)) hx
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
    have sz := card_le_card (union_subset h.left_subset (filter_subset (G.Adj z) L))
    have dz := deg z (mem_insert_self _ _)
    obtain ⟨F',h',n',old'⟩ := h.extend (S := L.filter (G.Adj z)) fresh old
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
  obtain ⟨b,hb,ba⟩ := another (hr.trans (deg x hx)) a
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
  obtain ⟨F',h',_,_⟩ := h.extend (S := S) fresh old
    (fun z hz => (mem_filter.mp (sy hz)).2) (by omega)
  apply no
  apply h'.close cl hm
  rw [card_insert_of_notMem fresh, card_union_of_disjoint dis, card_insert_of_notMem nx]
  omega


end Insertion

variable {P W : Finset V} {k a : ℕ}

/-- Insertion with an arbitrary number of rows. Choose any set of exactly
`a + 1` neighbors of one row and force equality with it at every other row. -/
theorem common_green_neighborhood_of_ge_r
    (hk : 4 ≤ k) (ha : a ≤ k - 1) (np : P.card + a = 2 * k)
    (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) (ds : Disjoint P W)
    (hr : 2 ≤ a + 1) (nw : a + 1 ≤ W.card)
    (deg : ∀ x ∈ W, a + 1 ≤ (P.filter (G.Adj x)).card) :
    ∃ S ⊆ P, S.card = a + 1 ∧ ∀ x ∈ W, P.filter (G.Adj x) = S := by
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (hr.trans nw)
  obtain ⟨S,sy,ns⟩ := exists_subset_card_eq (deg y hy)
  have hp : 2 ≤ P.card := by omega
  have force {z t : V} := Insertion.force (S := S) (x := z) (y := t)
    (hp.trans (by omega)) noG cl ds hr (by omega) nw deg
  refine ⟨S,sy.trans (filter_subset _ _),ns,?_⟩
  intro z hz
  by_cases zy : z = y
  · subst z
    exact force hy hx xy.symm (force hx hy xy sy ns).symm.subset ns
  exact force hz hy zy sy ns

/-- A single exterior vertex with two neighbors would subdivide a clique edge. -/
theorem full_clique_exterior_degree (hk : 4 ≤ k) (np : P.card = 2 * k)
    (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) {x : V} (hx : x ∉ P) :
    (P.filter (G.Adj x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨la,xa⟩ := mem_filter.mp ha
  obtain ⟨lb,xb⟩ := mem_filter.mp hb
  by_contra ab
  obtain ⟨F,h,_,_⟩ := Insertion.firstStep la lb ab xa xb hx
  exact noG (h.close cl (by omega) (by rw [card_insert_of_notMem hx,np]))

theorem few_high_green (hk : 4 ≤ k) (ha : a ≤ k - 1) (np : P.card + a = 2 * k)
    (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (cl : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) (ds : Disjoint P W) :
    (W.filter (fun x => a + 2 ≤ (P.filter (G.Adj x)).card)).card ≤ a := by
  let H := W.filter (fun x => a + 2 ≤ (P.filter (G.Adj x)).card)
  change H.card ≤ a
  by_contra! big
  have sub : H ⊆ W := filter_subset _ _
  have deg : ∀ x ∈ H, a + 2 ≤ (P.filter (G.Adj x)).card := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  have bad := deg x hx
  by_cases h : a = 0
  · have := full_clique_exterior_degree hk (by omega) noG cl (disjoint_right.mp ds (sub hx))
    omega
  obtain ⟨S,_,ns,same⟩ := common_green_neighborhood_of_ge_r hk ha np noG cl
    (ds.mono_right sub) (by omega) big (fun z hz => Nat.le_of_succ_le (deg z hz))
  rw [same x hx, ns] at bad
  omega


end UniformBridge
