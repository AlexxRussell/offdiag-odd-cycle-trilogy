module

public import OffDiagTrilogy.C7Outer

@[expose] public section

/-!
# Counting incidences near a vertex

Take columns A among the neighbors of v, and rows B outside A and v.
Keep the edges inside A and the edges between A and B. A five-edge
path between columns would close through v to form a seven-cycle.

The main lemma `Fan.peel` bounds the number of retained edges. Deleting
vertices of degree at most two costs at most two edges per vertex. In
the remaining graph, `Core.piece` separates columns incident to at least
three rows, together with their rows. The other columns and rows still
cost at most two edges per vertex by `Core.light`. Only a pair of sets
with minimum degree three across the cut needs further analysis.
-/

namespace OffDiagOdd.C7
open SimpleGraph Finset

variable {G : Graph} [DecidableRel G.Adj] {A B C H P X : VS} {v x y z a b c d e : V}

lemma apart (h : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun eq => disjoint_left.mp h ha (eq ▸ hb)

lemma mono_deg (G : Graph) [DecidableRel G.Adj] (h : A ⊆ B) (x : V) :
    deg G A x ≤ deg G B x := card_le_card (filter_subset_filter _ h)

lemma deg_add (G : Graph) [DecidableRel G.Adj] (h : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  simpa [cut] using cut_add_right G h {x}

lemma deg_lt (G : Graph) [DecidableRel G.Adj] (hx : x ∈ A) : deg G A x < A.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => ((mem_nb G).mp (h hx)).2.ne rfl⟩

lemma pick2 (h : 2 ≤ deg G A x) (a : V) : ∃ b ∈ A, G.Adj x b ∧ b ≠ a := by
  obtain ⟨b,hb,ho⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : VS).card < (nb G A x).card by rw [card_singleton]; exact h)
  exact ⟨b,((mem_nb G).mp hb).1,((mem_nb G).mp hb).2,mt mem_singleton.mpr ho⟩

structure Fan (G : Graph) (v : V) (A B : VS) : Prop where
  no : ¬ cycleGraph 7 ⊑ G
  root : ∀ a ∈ A, G.Adj v a
  out : v ∉ B
  dis : Disjoint A B

omit [DecidableRel G.Adj] in
lemma Fan.sub (f : Fan G v A B) (s : C ⊆ A) (t : H ⊆ B) : Fan G v C H :=
  ⟨f.no, fun _ h => f.root _ (s h), fun h => f.out (t h), f.dis.mono s t⟩

omit [DecidableRel G.Adj] in
lemma Fan.path (f : Fan G v A B) (hx : x ∈ A) (ha : a ≠ v) (hb : b ≠ v)
    (hc : c ≠ v) (hd : d ≠ v) (hy : y ∈ A)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (dy : G.Adj d y)
    (nd : [x,a,b,c,d,y].Nodup) : False := by
  apply f.no
  refine cycle7 G (List.nodup_cons.mpr ⟨?_,nd⟩) (f.root _ hx) xa ab bc cd dy (f.root _ hy).symm
  simp [(f.root _ hx).ne,ha.symm,hb.symm,hc.symm,hd.symm,(f.root _ hy).ne]

structure Core (G : Graph) [DecidableRel G.Adj] (v : V) (A B : VS) extends Fan G v A B where
  col : ∀ a ∈ A, 3 ≤ deg G A a + deg G B a
  row : ∀ x ∈ B, 3 ≤ deg G A x

omit [DecidableRel G.Adj] in
lemma Fan.ne (f : Fan G v A B) (hx : x ∈ B) : x ≠ v := fun eq => f.out (eq ▸ hx)

/-- If y had another neighbor d, the path b-a-x-c-y-d would close through v. -/
lemma Fan.lock (f : Fan G v A B) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ac : a ≠ c) (bc : b ≠ c)
    (ab : G.Adj a b) (xa : G.Adj x a) (xc : G.Adj x c) (yc : G.Adj y c) :
    nb G A y ⊆ {a,b,c} := by
  intro d hd
  obtain ⟨hd,yd⟩ := (mem_nb G).mp hd
  by_contra ho
  simp only [mem_insert,mem_singleton,not_or] at ho
  refine f.path hb (f.root _ ha).ne.symm (f.ne hx) (f.root _ hc).ne.symm (f.ne hy) hd
    ab.symm xa.symm xc yc.symm yd ?_
  simp [ab.ne.symm,bc,ac,ne,Ne.symm ho.1,Ne.symm ho.2.1,Ne.symm ho.2.2,
    apart f.dis ha hx,apart f.dis hb hx,apart f.dis hb hy,apart f.dis ha hy,
    xc.ne,yc.ne.symm,(apart f.dis hd hx).symm,yd.ne]

lemma Core.twin (f : Core G v A B) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ac : a ≠ c) (bc : b ≠ c)
    (ab : G.Adj a b) (xa : G.Adj x a) (xc : G.Adj x c) (yc : G.Adj y c) :
    nb G A x = {a,b,c} ∧ nb G A y = {a,b,c} := by
  have size : ({a,b,c} : VS).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab.ne,ac]),card_pair bc]
  have t := eq_of_subset_of_card_le (f.lock hx hy ne ha hb hc ac bc ab xa xc yc)
    (size.le.trans (f.row _ hy))
  have ya := ((mem_nb G).mp (show a ∈ nb G A y by rw [t]; simp)).2
  exact ⟨eq_of_subset_of_card_le (f.lock hy hx ne.symm ha hb hc ac bc ab ya yc xc)
    (size.le.trans (f.row _ hx)),t⟩

lemma Core.group (f : Core G v A B) (hx : x ∈ B) (hd : d ∈ A)
    (xd : G.Adj x d) (many : 2 ≤ deg G B d)
    (ha : a ∈ A) (xa : G.Adj x a) : 2 ≤ deg G B a := by
  by_contra! few
  have two := f.col a ha
  obtain ⟨b,hb,ab,bd⟩ := pick2 (show 2 ≤ deg G A a by omega) d
  obtain ⟨y,hy,dy,yx⟩ := pick2 many x
  have ad : a ≠ d := by rintro rfl; omega
  have t := (f.twin hx hy yx.symm ha hb hd ad bd ab xa xd dy.symm).2
  have ya := ((mem_nb G).mp (show a ∈ nb G A y by rw [t]; simp)).2
  exact yx (card_le_one.mp (show (nb G B a).card ≤ 1 from Nat.le_of_lt_succ few)
    y ((mem_nb G).mpr ⟨hy,ya.symm⟩) x ((mem_nb G).mpr ⟨hx,xa.symm⟩))

lemma Core.closed (f : Core G v A B) (hx : x ∈ B) (hd : d ∈ A)
    (xd : G.Adj x d) (many : 2 ≤ deg G B d)
    (ha : a ∈ A) (xa : G.Adj x a) (hb : b ∈ A) (ab : G.Adj a b) :
    G.Adj x b ∧ deg G A x = 3 := by
  obtain ⟨c,hc,xc,ca,cb⟩ := pick3 (f.row _ hx) a b
  obtain ⟨y,hy,cy,yx⟩ := pick2 (f.group hx hd xd many hc xc) x
  have t := (f.twin hx hy yx.symm ha hb hc ca.symm cb.symm ab xa xc cy.symm).1
  refine ⟨((mem_nb G).mp (show b ∈ nb G A x by rw [t]; simp)).2,?_⟩
  rw [deg,t,card_insert_of_notMem (by simp [ab.ne,ca.symm]),card_pair cb.symm]

lemma Core.thick (f : Core G v A B) (hx : x ∈ B) (hd : d ∈ A)
    (xd : G.Adj x d) (many : 3 ≤ deg G B d)
    (ha : a ∈ A) (xa : G.Adj x a) : 3 ≤ deg G B a := by
  by_contra! few
  have h := f.col a ha
  obtain ⟨b,bm⟩ := card_pos.mp (show 0 < (nb G A a).card from by change 0 < deg G A a; omega)
  obtain ⟨hb,ab⟩ := (mem_nb G).mp bm
  have k := f.closed hx hd xd (by omega) ha xa hb ab
  have ad : a ≠ d := by rintro rfl; omega
  by_cases db : d = b
  · subst b
    apply few.not_ge
    refine many.trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz,dz⟩ := (mem_nb G).mp hz
    exact (mem_nb G).mpr ⟨hz,(f.closed hz hd dz.symm (by omega) hd dz.symm ha ab.symm).1.symm⟩
  apply few.not_ge
  refine many.trans (card_le_card ?_)
  intro z hz
  obtain ⟨hz,dz⟩ := (mem_nb G).mp hz
  by_cases xz : x = z
  · exact (mem_nb G).mpr ⟨hz,xz ▸ xa.symm⟩
  have t := (f.twin hx hz xz ha hb hd ad (Ne.symm db) ab xa xd dz.symm).2
  exact (mem_nb G).mpr ⟨hz,(((mem_nb G).mp (show a ∈ nb G A z by rw [t]; simp)).2).symm⟩

/-- After removing shared columns, rows have disjoint supports. -/
structure Thin (G : Graph) [DecidableRel G.Adj] (v : V) (A B : VS) extends Core G v A B where
  one : ∀ a ∈ A, deg G B a ≤ 1

lemma Thin.unique (f : Thin G v A B) (hx : x ∈ B) (hy : y ∈ B) (ha : a ∈ A)
    (xa : G.Adj x a) (ya : G.Adj y a) : x = y :=
  card_le_one.mp (f.one a ha) _ ((mem_nb G).mpr ⟨hx,xa.symm⟩) _ ((mem_nb G).mpr ⟨hy,ya.symm⟩)

lemma Thin.three (f : Thin G v A B) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A) (xa : G.Adj x a) (ab : G.Adj a b) (yb : G.Adj y b) :
    False := by
  obtain ⟨c,hc,xc,ca,cb⟩ := pick3 (f.row x hx) a b
  obtain ⟨d,hd,yd,da,db⟩ := pick3 (f.row y hy) a b
  have cd : c ≠ d := by rintro rfl; exact ne (f.unique hx hy hc xc yd)
  refine f.path hc (f.ne hx) (f.root _ ha).ne.symm (f.root _ hb).ne.symm (f.ne hy) hd
    xc.symm xa ab yb.symm yd ?_
  simp [xc.ne.symm,ca,cb,apart f.dis hc hy,cd,xa.ne,(apart f.dis hb hx).symm,
    ne,(apart f.dis hd hx).symm,ab.ne,apart f.dis ha hy,da.symm,yb.ne.symm,db.symm,yd.ne]

lemma Thin.four (f : Thin G v A B) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (xa : G.Adj x a) (ab : G.Adj a b)
    (bc : G.Adj b c) (yc : G.Adj y c) : False := by
  have ac : a ≠ c := by rintro rfl; exact ne (f.unique hx hy ha xa yc)
  have two := f.col c hc
  have := f.one c hc
  obtain ⟨d,hd,cd,db⟩ := pick2 (show 2 ≤ deg G A c by omega) b
  have ad : a ≠ d := by rintro rfl; exact f.three hx hy ne ha hc xa cd.symm yc
  obtain ⟨e,he,xe,ea,eb⟩ := pick3 (f.row x hx) a b
  have ec : e ≠ c := by rintro rfl; exact ne (f.unique hx hy he xe yc)
  have ed : e ≠ d := by rintro rfl; exact f.three hx hy ne he hc xe cd.symm yc
  refine f.path he (f.ne hx) (f.root _ ha).ne.symm (f.root _ hb).ne.symm
    (f.root _ hc).ne.symm hd xe.symm xa ab bc cd ?_
  simp [xe.ne.symm,ea,eb,ec,ed,xa.ne,(apart f.dis hb hx).symm,(apart f.dis hc hx).symm,
    (apart f.dis hd hx).symm,ab.ne,ac,ad,bc.ne,db.symm,cd.ne]

lemma Thin.start (f : Thin G v A B) (hx : x ∈ B) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hy : y ∈ A)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (dy : G.Adj d y) (nd : [x,a,b,c,d,y].Nodup) : False := by
  have ra := (f.root _ ha).ne.symm
  have rb := (f.root _ hb).ne.symm
  have rc := (f.root _ hc).ne.symm
  have rd := (f.root _ hd).ne.symm
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨t,ht,xt,ta,tb⟩ := pick3 (f.row x hx) a b
  by_cases tc : t = c
  · subst t
    refine f.path hb ra (f.ne hx) rc rd hy ab.symm xa.symm xt cd dy ?_
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]; grind
  by_cases td : t = d
  · subst t
    refine f.path hc rb ra (f.ne hx) rd hy bc.symm ab.symm xa.symm xt dy ?_
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]; grind
  refine f.path ht (f.ne hx) ra rb rc hd xt.symm xa ab bc cd ?_
  have := xt.ne
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]; grind

def links (G : Graph) (A : VS) : Graph where
  Adj x y := G.Adj x y ∧ (x ∈ A ∨ y ∈ A)
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance linksDec (G : Graph) [DecidableRel G.Adj] (A : VS) :
    DecidableRel (links G A).Adj := fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ (x ∈ A ∨ y ∈ A)))

lemma Thin.from_row (f : Thin G v A B) (hx : x ∈ B) (hb : b ∈ A ∪ B)
    (hc : c ∈ A ∪ B) (hd : d ∈ A ∪ B) (hy : y ∈ A ∪ B)
    (xa : (links G A).Adj x a) (ab : (links G A).Adj a b) (bc : (links G A).Adj b c)
    (cd : (links G A).Adj c d) (dy : (links G A).Adj d y) (nd : [x,a,b,c,d,y].Nodup) :
    False := by
  have ha := xa.2.resolve_left (disjoint_right.mp f.dis hx)
  have t := nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at t
  rcases mem_union.mp hb with hb|hb
  case inr => exact t.1.2.1 (f.unique hx hb ha xa.1 ab.1.symm)
  rcases mem_union.mp hc with hc|hc
  case inr => exact f.three hx hc t.1.2.2.1 ha hb xa.1 ab.1 bc.1.symm
  rcases mem_union.mp hd with hd|hd
  case inr => exact f.four hx hd t.1.2.2.2.1 ha hb hc xa.1 ab.1 bc.1 cd.1.symm
  rcases mem_union.mp hy with hy|hy
  · exact f.start hx ha hb hc hd hy xa.1 ab.1 bc.1 cd.1 dy.1 nd
  obtain ⟨u,hu,xu,ua,ub⟩ := pick3 (f.row x hx) a b
  have ne : x ≠ y := t.1.2.2.2.2.1
  have uc : u ≠ c := by rintro rfl; exact f.three hx hy ne hu hd xu cd.1 dy.1.symm
  have ud : u ≠ d := by rintro rfl; exact ne (f.unique hx hy hu xu dy.1.symm)
  refine f.path hu (f.ne hx) (f.root _ ha).ne.symm (f.root _ hb).ne.symm
    (f.root _ hc).ne.symm hd xu.symm xa.1 ab.1 bc.1 cd.1 ?_
  have := xu.ne
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]; grind

lemma Thin.bound (f : Thin G v A B) : cut G A A + 2 * cut G B A ≤ 4*(A.card+B.card) := by
  let L := links G A
  have eq (a : V) (ha : a ∈ A) (S : VS) : deg L S a = deg G S a := by
    unfold deg
    congr 1
    ext y
    simp [mem_nb,L,links,ha]
  have rev (b : V) (hb : b ∈ B) : deg L (A ∪ B) b = deg G A b := by
    unfold deg
    congr 1
    ext y
    simp [mem_nb,L,links,disjoint_right.mp f.dis hb]
    grind
  have md : ∀ x ∈ A ∪ B, 3 ≤ deg L (A ∪ B) x := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rw [eq _ h,deg_add G f.dis]; exact f.col _ h
    rw [rev _ h]; exact f.row _ h
  have cap : cut L (A ∪ B) (A ∪ B) ≤ (A ∪ B).card * 4 := by
    apply cut_le
    apply path_max_four _ md
    intro x a b c d y hx ha hb hc hd hy xa ab bc cd dy nd
    rcases mem_union.mp hx with hx|hx
    case inr => exact f.from_row hx hb hc hd hy xa ab bc cd dy nd
    rcases mem_union.mp hy with hy|hy
    · have nv (z) (h : z ∈ A ∪ B) : z ≠ v := (mem_union.mp h).elim
        (fun k => (f.root _ k).ne.symm) (fun k => f.ne k)
      exact f.path hx (nv _ ha) (nv _ hb) (nv _ hc) (nv _ hd) hy xa.1 ab.1 bc.1 cd.1 dy.1 nd
    exact f.from_row hy hc hb ha (mem_union_left _ hx) dy.symm cd.symm bc.symm ab.symm xa.symm
      (by simp at nd ⊢; grind)
  have u : cut L A (A ∪ B) = cut G A (A ∪ B) := sum_congr rfl fun a h => eq _ h _
  have w : cut L B (A ∪ B) = cut G B A := sum_congr rfl rev
  rw [cut_add _ f.dis,u,w,cut_add_right _ f.dis,cut_comm G A B,card_union_of_disjoint f.dis] at cap
  omega

/-- Columns with two or more incidences form a closed part of the core. -/
def cols (G : Graph) [DecidableRel G.Adj] (A B : VS) (k : ℕ) :=
  A.filter fun a => k ≤ deg G B a

def rows (G : Graph) [DecidableRel G.Adj] (B P : VS) :=
  B.filter fun x => ∃ a ∈ P, G.Adj x a

lemma deg_of_closed (G : Graph) [DecidableRel G.Adj] (s : C ⊆ A)
    (h : ∀ b ∈ A, G.Adj a b → b ∈ C) : deg G C a = deg G A a :=
  le_antisymm (mono_deg G s _) (card_le_card fun _ hb =>
    (mem_nb G).mpr ⟨h _ ((mem_nb G).mp hb).1 ((mem_nb G).mp hb).2, ((mem_nb G).mp hb).2⟩)

structure Piece (G : Graph) [DecidableRel G.Adj] (A B P X : VS) : Prop where
  ps : P ⊆ A
  xs : X ⊆ B
  within : ∀ a ∈ P, ∀ b ∈ A, G.Adj a b → b ∈ P
  left : ∀ a ∈ P, ∀ x ∈ B, G.Adj a x → x ∈ X
  right : ∀ x ∈ X, ∀ a ∈ A, G.Adj x a → a ∈ P

/-- For either threshold, sharing a row preserves the degree threshold.
Edges between columns also stay within the selected set. -/
lemma Core.piece (f : Core G v A B) (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 3) :
    Piece G A B (cols G A B k) (rows G B (cols G A B k)) := by
  have go (x) (hx : x ∈ rows G B (cols G A B k)) (a) (ha : a ∈ A) (xa : G.Adj x a) :
      a ∈ cols G A B k := by
    obtain ⟨xb,d,hd,xd⟩ := mem_filter.mp hx
    obtain ⟨dd,m⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨ha,?_⟩
    rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
    · exact f.group xb dd xd m ha xa
    exact f.thick xb dd xd m ha xa
  refine ⟨filter_subset _ _,filter_subset _ _,?_,fun a ha x hx ax =>
    mem_filter.mpr ⟨hx,a,ha,ax.symm⟩,go⟩
  intro a ha b hb ab
  obtain ⟨aa,m⟩ := mem_filter.mp ha
  obtain ⟨x,hx,ax,_⟩ := pick2 (lo.trans m) a
  exact go x (mem_filter.mpr ⟨hx,a,ha,ax.symm⟩) b hb
    (f.closed hx aa ax.symm (lo.trans m) aa ax.symm hb ab).1

lemma Piece.rest (p : Piece G A B P X) : Piece G A B (A \ P) (B \ X) where
  ps := sdiff_subset
  xs := sdiff_subset
  within _ ha _ hb ab := mem_sdiff.mpr ⟨hb,fun bp =>
    (mem_sdiff.mp ha).2 (p.within _ bp _ (mem_sdiff.mp ha).1 ab.symm)⟩
  left _ ha _ hx ax := mem_sdiff.mpr ⟨hx,fun xp =>
    (mem_sdiff.mp ha).2 (p.right _ xp _ (mem_sdiff.mp ha).1 ax.symm)⟩
  right _ hx _ ha xa := mem_sdiff.mpr ⟨ha,fun ap =>
    (mem_sdiff.mp hx).2 (p.left _ ap _ (mem_sdiff.mp hx).1 xa.symm)⟩

lemma Piece.core (p : Piece G A B P X) (f : Core G v A B) : Core G v P X where
  toFan := f.sub p.ps p.xs
  col a ha := by
    rw [deg_of_closed G p.ps (p.within a ha),deg_of_closed G p.xs (p.left a ha)]
    exact f.col _ (p.ps ha)
  row x hx := by
    rw [deg_of_closed G p.ps (p.right x hx)]
    exact f.row _ (p.xs hx)

lemma Piece.split (p : Piece G A B P X) :
    cut G A A = cut G P P + cut G (A \ P) (A \ P) ∧
    cut G B A = cut G X P + cut G (B \ X) (A \ P) := by
  have e := cut_add G (disjoint_sdiff : Disjoint P (A \ P)) A
  have l := cut_add G (disjoint_sdiff : Disjoint X (B \ X)) A
  rw [union_sdiff_of_subset p.ps] at e
  rw [union_sdiff_of_subset p.xs] at l
  exact ⟨e.trans (congrArg₂ _ (sum_congr rfl fun a ha =>
    (deg_of_closed G p.ps (p.within a ha)).symm) (sum_congr rfl fun a ha =>
    (deg_of_closed G p.rest.ps (p.rest.within a ha)).symm)),
    l.trans (congrArg₂ _ (sum_congr rfl fun x hx => (deg_of_closed G p.ps (p.right x hx)).symm)
      (sum_congr rfl fun x hx => (deg_of_closed G p.rest.ps (p.rest.right x hx)).symm))⟩

/-- Split off columns meeting two rows. On this part each column has at
most two neighbors among the columns, and every row has degree three.
On the rest, disjoint row supports allow the path bound `Thin.bound`. -/
lemma Core.light (f : Core G v A B) (low : ∀ a ∈ A, deg G B a ≤ 2) :
    cut G A A + 2 * cut G B A ≤ 4*(A.card+B.card) := by
  let P := cols G A B 2
  let X := rows G B P
  have p : Piece G A B P X := f.piece 2 le_rfl (by decide)
  have thin : Thin G v (A \ P) (B \ X) := by
    refine ⟨p.rest.core f,fun a ha => (mono_deg G p.rest.xs a).trans ?_⟩
    obtain ⟨ha,h⟩ := mem_sdiff.mp ha
    exact Nat.le_of_not_gt fun t => h (mem_filter.mpr ⟨ha,t⟩)
  have ca : cut G P P ≤ P.card * 2 := by
    apply cut_le
    intro a ha
    obtain ⟨aa,m⟩ := mem_filter.mp ha
    obtain ⟨x,hx,ax,_⟩ := pick2 m a
    have col := f.col a aa
    have := low a aa
    obtain ⟨b,bt⟩ := card_pos.mp (show 0 < (nb G A a).card from by change 0 < deg G A a; omega)
    obtain ⟨hb,ab⟩ := (mem_nb G).mp bt
    have size := (f.closed hx aa ax.symm m aa ax.symm hb ab).2
    have lt := card_lt_card (show nb G P a ⊂ nb G A x from
      ⟨fun b h => (mem_nb G).mpr ⟨p.ps ((mem_nb G).mp h).1,
        (f.closed hx aa ax.symm m aa ax.symm (p.ps ((mem_nb G).mp h).1) ((mem_nb G).mp h).2).1⟩,
      fun h => ((mem_nb G).mp (h ((mem_nb G).mpr ⟨aa,ax.symm⟩))).2.ne rfl⟩)
    change deg G P a < deg G A x at lt
    omega
  have cb : cut G X P ≤ X.card * 3 := by
    apply cut_le
    intro x hx
    obtain ⟨hx,a,ha,xa⟩ := mem_filter.mp hx
    obtain ⟨aa,m⟩ := mem_filter.mp ha
    have col := f.col a aa
    have := low a aa
    obtain ⟨b,bt⟩ := card_pos.mp (show 0 < (nb G A a).card from by change 0 < deg G A a; omega)
    obtain ⟨hb,ab⟩ := (mem_nb G).mp bt
    exact (mono_deg G p.ps x).trans (f.closed hx aa xa m aa xa hb ab).2.le
  have cc : cut G X P ≤ P.card * 2 := by
    rw [cut_comm]
    exact cut_le G fun a ha => (mono_deg G p.xs a).trans (low _ (p.ps ha))
  have := thin.bound
  obtain ⟨u,w⟩ := p.split
  have := card_sdiff_add_card_eq_card p.ps
  have := card_sdiff_add_card_eq_card p.xs
  omega

structure Dense (G : Graph) [DecidableRel G.Adj] (v : V) (P X : VS) extends Core G v P X where
  many : ∀ a ∈ P, 3 ≤ deg G X a

/-- Twice the number of edges inside A or between A and B. -/
def weight (G : Graph) [DecidableRel G.Adj] (A B : VS) := cut G A A + 2 * cut G B A

lemma erase_cut (G : Graph) [DecidableRel G.Adj] (ha : a ∈ A) :
    cut G A A = cut G (A.erase a) (A.erase a) + 2 * deg G A a := by
  have sp := cut_split G (show Disjoint {a} (A.erase a) by simp)
  have u : ({a} : VS) ∪ A.erase a = A := by simp [ha]
  have s : cut G {a} (A.erase a) = deg G A a := by
    rw [cut,sum_singleton]
    exact deg_of_closed G (erase_subset _ _) fun _ h e => mem_erase.mpr ⟨e.ne.symm,h⟩
  rw [u,s,cut_zero G (show ∀ i ∈ ({a} : VS), ∀ j ∈ ({a} : VS), ¬ G.Adj i j by simp)] at sp
  omega

lemma Fan.peel (f : Fan G v A B) :
    ∃ P ⊆ A, ∃ X ⊆ B, Dense G v P X ∧
      weight G A B + 4 * (P.card + X.card) ≤ weight G P X + 4 * (A.card + B.card) := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    let H := B.filter fun x => 3 ≤ deg G A x
    have hs : H ⊆ B := filter_subset _ _
    have small : cut G (B \ H) A ≤ (B \ H).card * 2 := by
      apply cut_le
      intro x hx
      exact Nat.le_of_not_gt fun t => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,t⟩)
    have sp := cut_add G (disjoint_sdiff : Disjoint H (B \ H)) A
    rw [union_sdiff_of_subset hs] at sp
    have := card_sdiff_add_card_eq_card hs
    by_cases m : ∀ a ∈ A, 3 ≤ deg G A a + deg G H a
    · have c : Core G v A H := ⟨f.sub (Subset.refl _) hs,m,fun _ h => (mem_filter.mp h).2⟩
      let P := cols G A H 3
      let X := rows G H P
      have p : Piece G A H P X := c.piece 3 (by decide) le_rfl
      have d : Dense G v P X := by
        refine ⟨p.core c, fun a ha => ?_⟩
        rw [deg_of_closed G p.xs (p.left a ha)]
        exact (mem_filter.mp ha).2
      refine ⟨P,p.ps,X,p.xs.trans hs,d,?_⟩
      have t := (p.rest.core c).light (fun a ha => (mono_deg G p.rest.xs a).trans
        (Nat.le_of_not_gt fun w => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,w⟩)))
      obtain ⟨u,w⟩ := p.split
      have := card_sdiff_add_card_eq_card p.ps
      have := card_sdiff_add_card_eq_card p.xs
      unfold weight
      omega
    push Not at m
    obtain ⟨a,ha,k⟩ := m
    obtain ⟨P,ps,X,xs,d,h⟩ := ih _ (erase_ssubset ha) (f.sub (erase_subset _ _) hs)
    refine ⟨P,ps.trans (erase_subset _ _),X,xs.trans hs,d,?_⟩
    have e := erase_cut G ha
    have l : cut G H A = deg G H a + cut G H (A.erase a) := by
      have t := cut_add_right G (show Disjoint {a} (A.erase a) by simp) H
      rw [show ({a} : VS) ∪ A.erase a = A by simp [ha],cut_comm G H {a}] at t
      simpa [cut] using t
    rw [card_erase_of_mem ha] at h
    have := card_pos.mpr ⟨a,ha⟩
    unfold weight at *
    omega

lemma Fan.sparse (f : Fan G v A B) : cut G A A ≤ 4 * A.card := by
  obtain ⟨P,_,X,xs,d,h⟩ := (f.sub (Subset.refl _) (empty_subset _)).peel
  have xe := subset_empty.mp xs
  subst X
  have pe : P = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => by
    have := d.many a ha
    simp [deg,nb] at this
  subst P
  simpa [weight,cut] using h

end OffDiagOdd.C7
