module

public import OffDiagTrilogy.C7Counts

@[expose] public section

namespace OffDiagOdd.C7
open SimpleGraph Finset

variable {G : Graph} [DecidableRel G.Adj] {S A B : VS} {v : V}

/-- Each vertex of S has a chosen neighbor in A. A is contained in the
neighborhood of the root and S is disjoint from both A and the root. -/
structure Marked (G : Graph) [DecidableRel G.Adj] (v : V) (A S : VS) (f : V → V) : Prop where
  root : ∀ a ∈ A, G.Adj v a
  outside : v ∉ S
  dis : Disjoint A S
  mem : ∀ x ∈ S, f x ∈ A
  edge : ∀ x ∈ S, G.Adj x (f x)
  avoid : ¬ cycleGraph 7 ⊑ G

variable {f : V → V} {a b c d x y : V}

lemma Marked.three (m : Marked G v A S f)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) : f a = f d := by
  by_contra ne
  have out (u) (hu : u ∈ S) (w) (hw : w ∈ S) : f u ≠ w :=
    fun e => disjoint_left.mp m.dis (m.mem u hu) (e.symm ▸ hw)
  have rt (w) (hw : w ∈ S) : v ≠ w := fun e => m.outside (e.symm ▸ hw)
  have va := m.root _ (m.mem a ha)
  have vd := m.root _ (m.mem d hd)
  apply m.avoid
  refine cycle7 G ?_ va (m.edge a ha).symm ab bc cd (m.edge d hd) vd.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  exact ⟨⟨va.ne,rt _ ha,rt _ hb,rt _ hc,rt _ hd,vd.ne,by simp⟩,
    ⟨out _ ha _ ha,out _ ha _ hb,out _ ha _ hc,out _ ha _ hd,ne,by simp⟩,
    ⟨ab.ne,ac,ad,(out _ hd _ ha).symm,by simp⟩,
    ⟨bc.ne,bd,(out _ hd _ hb).symm,by simp⟩,
    ⟨cd.ne,(out _ hd _ hc).symm,by simp⟩,⟨(out _ hd _ hd).symm,by simp⟩,by simp⟩

lemma pick3 (h : 3 ≤ deg G S x) (a b : V) : ∃ c ∈ S, G.Adj x c ∧ c ≠ a ∧ c ≠ b := by
  have k : ({a,b} : VS).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨c,hc,ho⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : VS).card < (nb G S x).card from lt_of_lt_of_le (by omega) h)
  simp only [mem_insert,mem_singleton,not_or] at ho
  exact ⟨c,((mem_nb G).mp hc).1,((mem_nb G).mp hc).2,ho⟩

/-- In a subgraph of minimum degree three all neighbors of a vertex
have the same chosen attachment. -/
lemma Marked.two (m : Marked G v A S f) (md : ∀ x ∈ S, 3 ≤ deg G S x)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) : f a = f c := by
  by_cases ac : a = c
  · rw [ac]
  obtain ⟨p,hp,bp,pa,pc⟩ := pick3 (md b hb) a c
  obtain ⟨q,hq,pq,qb,qa⟩ := pick3 (md p hp) b a
  by_cases qc : q = c
  · subst q
    obtain ⟨r,hr,pr,rb,rc⟩ := pick3 (md p hp) b c
    by_cases ra : r = a
    · subst r
      rw [m.three ha hp hc hb pr.symm pq bc.symm ac ab.ne bp.ne.symm,
        m.three hc hp ha hb pq.symm pr ab (Ne.symm ac) bc.ne.symm bp.ne.symm]
    exact (m.three ha hb hp hr ab bp pr pa.symm (Ne.symm ra) rb.symm).trans
      (m.three hc hb hp hr bc.symm bp pr pc.symm rc.symm rb.symm).symm
  exact (m.three ha hb hp hq ab bp pq pa.symm qa.symm qb.symm).trans
    (m.three hc hb hp hq bc.symm bp pq pc.symm (Ne.symm qc) qb.symm).symm

lemma Marked.five (m : Marked G v A S f) (md : ∀ x ∈ S, 3 ≤ deg G S x)
    (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hy : y ∈ S)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (dy : G.Adj d y) (nd : [x,a,b,c,d,y].Nodup) : False := by
  have t := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at t
  have xc : x ≠ c := t.1.2.2.1
  have xb : x ≠ b := t.1.2.1
  have ac : a ≠ c := t.2.1.2.1
  have eq := (m.three hx ha hb hc xa ab bc xb xc ac).trans (m.two md hc hd hy cd dy)
  have e := m.edge x hx
  rw [eq] at e
  apply m.avoid
  refine cycle7 G ?_ e.symm xa ab bc cd dy (m.edge y hy)
  apply List.nodup_cons.mpr
  refine ⟨fun h => disjoint_left.mp m.dis (m.mem y hy) ?_, nd⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h <;> rw [h] <;> assumption

lemma path_max_four
    (path : ∀ {x a b c d y : V}, x ∈ S → a ∈ S → b ∈ S → c ∈ S → d ∈ S → y ∈ S →
      G.Adj x a → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d y →
      [x,a,b,c,d,y].Nodup → False)
    (md : ∀ x ∈ S, 3 ≤ deg G S x)
    (u : V) (hu : u ∈ S) : deg G S u ≤ 4 := by
  by_contra! big
  have trap {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
      (up : G.Adj u p) (pq : G.Adj p q) (qr : G.Adj q r)
      (uq : u ≠ q) (ur : u ≠ r) (pr : p ≠ r) :
      ∀ z ∈ S, G.Adj r z → z = u ∨ z = p ∨ z = q := by
    intro z hz rz
    by_contra! n
    have card : ({p,q,r,z} : VS).card ≤ 4 := by
      have k := card_insert_le p ({q,r,z} : VS)
      have l := card_insert_le q ({r,z} : VS)
      have i := card_insert_le r ({z} : VS)
      rw [card_singleton] at i
      omega
    obtain ⟨t,ht,to'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,q,r,z} : VS).card < (nb G S u).card from Nat.lt_of_le_of_lt card big)
    obtain ⟨ht,ut⟩ := (mem_nb G).mp ht
    refine path ht hu hp hq hr hz ut.symm up pq qr rz ?_
    simp only [mem_insert,mem_singleton,not_or] at to'
    simp [to'.1,to'.2.1,to'.2.2.1,to'.2.2.2,ut.ne.symm,up.ne,uq,ur,pq.ne,pr,qr.ne,
      rz.ne,Ne.symm n.1,Ne.symm n.2.1,Ne.symm n.2.2]
  obtain ⟨p,hp,up,_,_⟩ := pick3 (md u hu) u u
  obtain ⟨q,hq,pq,qu,_⟩ := pick3 (md p hp) u u
  obtain ⟨r,hr,qr,ru,rp⟩ := pick3 (md q hq) u p
  have tr := trap hp hq hr up pq qr qu.symm ru.symm rp.symm
  have ur : G.Adj u r := by
    obtain ⟨z,hz,e,zp,zq⟩ := pick3 (md r hr) p q
    have ze := (tr z hz e).resolve_right (not_or.mpr ⟨zp,zq⟩)
    exact ze ▸ e.symm
  have tp := trap hr hq hp ur qr.symm pq.symm qu.symm up.ne rp
  have card : ({p,q,r} : VS).card < (nb G S u).card := by
    rw [card_insert_of_notMem (by simp [pq.ne,rp.symm]),card_pair qr.ne]
    exact Nat.lt_trans (by decide : 3 < 4) big
  obtain ⟨t,ht,to'⟩ := exists_mem_notMem_of_card_lt_card card
  obtain ⟨ht,ut⟩ := (mem_nb G).mp ht
  simp only [mem_insert,mem_singleton,not_or] at to'
  obtain ⟨z,hz,tz,zu,zq⟩ := pick3 (md t ht) u q
  have zp : z ≠ p := by
    rintro rfl
    exact (not_or.mpr ⟨ut.ne.symm,not_or.mpr ⟨to'.2.2,to'.2.1⟩⟩) (tp t ht tz.symm)
  have zr : z ≠ r := by
    rintro rfl
    exact (not_or.mpr ⟨ut.ne.symm,not_or.mpr ⟨to'.1,to'.2.1⟩⟩) (tr t ht tz.symm)
  exact path hz ht hu hp hq hr tz.symm ut.symm up pq qr (by
    simp [tz.ne.symm,zu,zp,zq,zr,ut.ne.symm,to'.1,to'.2.1,to'.2.2,up.ne,
      qu.symm,ru.symm,pq.ne,rp.symm,qr.ne])

lemma Marked.max_four (m : Marked G v A S f) (md : ∀ x ∈ S, 3 ≤ deg G S x)
    (u : V) (hu : u ∈ S) : deg G S u ≤ 4 :=
  path_max_four (m.five md) md u hu

/-- Repeatedly remove a vertex of degree at most two. In the remaining
subgraph all degrees are at most four by the path obstruction above. -/
lemma Marked.sparse (m : Marked G v A S f) : cut G S S ≤ 4*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases md : ∀ x ∈ S, 3 ≤ deg G S x
    · rw [mul_comm]
      exact cut_le G (m.max_four md)
    push Not at md
    obtain ⟨x,hx,k⟩ := md
    have sub := erase_subset x S
    have t := ih _ (erase_ssubset hx) ⟨m.root,fun h => m.outside (sub h),
      m.dis.mono_right sub,fun y hy => m.mem y (sub hy),fun y hy => m.edge y (sub hy),m.avoid⟩
    have sp := cut_split G (show Disjoint {x} (S.erase x) by simp)
    have u : ({x} : VS) ∪ S.erase x = S := by simp [hx]
    have z : cut G {x} {x} = 0 := cut_zero G (by simp)
    have l : cut G {x} (S.erase x) ≤ deg G S x := by
      rw [cut,sum_singleton]
      exact card_le_card (filter_subset_filter _ sub)
    rw [u,z] at sp
    rw [card_erase_of_mem hx] at t
    have := card_pos.mpr ⟨x,hx⟩
    omega

/-- X consists of vertices isolated in B with at least three neighbors in A.
A vertex outside X can meet at most one column supported by three such
rows, unless it already has at most two incidences in total. -/
lemma Marked.cross (m : Marked G v A B f)
    (X : VS) (xs : X ⊆ B) (heavy : ∀ x ∈ X, 3 ≤ deg G A x)
    (live : ∀ y ∈ B \ X, 3 ≤ deg G A y → ∃ w ∈ B, G.Adj y w) :
    cut G B A ≤ A.card * max 2 X.card + (B \ X).card * 2 := by
  let T := B.filter fun y => 3 ≤ deg G A y
  let L := A.filter fun b => deg G T b ≤ 2
  let R := A \ L
  have ls : L ⊆ A := filter_subset _ _
  have d : Disjoint L R := disjoint_sdiff
  have u : L ∪ R = A := union_sdiff_of_subset ls
  have cap (y) (hy : y ∈ B \ X) : deg G A y ≤ deg G L y + 2 := by
    by_cases h : 3 ≤ deg G A y
    · obtain ⟨w,hw,yw⟩ := live y hy h
      have sub : nb G A y ⊆ insert (f w) (nb G L y) := by
        intro b hb
        obtain ⟨ba,yb⟩ := (mem_nb G).mp hb
        by_cases e : f w = b
        · exact mem_insert.mpr (.inl e.symm)
        refine mem_insert_of_mem ((mem_nb G).mpr ⟨mem_filter.mpr ⟨ba,?_⟩,yb⟩)
        have s : nb G T b ⊆ {y,w} := by
          intro z hz
          obtain ⟨hz,bz⟩ := (mem_nb G).mp hz
          obtain ⟨hz,zt⟩ := mem_filter.mp hz
          by_contra out
          simp only [mem_insert,mem_singleton,not_or] at out
          exact no_shared m.avoid m.root m.outside m.dis (mem_sdiff.mp hy).1 hw hz
            (Ne.symm out.1) (Ne.symm out.2) yw ba yb bz.symm (m.mem w hw) (m.edge w hw) e zt
        exact (card_le_card s).trans (by rw [card_pair yw.ne])
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.le_succ _))
    · omega
  -- Charge the twice-covered columns only for incidences with heavy rows.
  let Y := (B \ X).filter fun y => 3 ≤ deg G A y
  have ys : Y ⊆ B \ X := filter_subset _ _
  have dy : Disjoint X Y := disjoint_sdiff.mono_right ys
  have col : cut G (X ∪ Y) L ≤ L.card * 2 := by
    rw [cut_comm]
    apply cut_le
    have st : X ∪ Y ⊆ T := by
      intro y hy
      rcases mem_union.mp hy with hy|hy
      · exact mem_filter.mpr ⟨xs hy,heavy y hy⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (ys hy)).1,(mem_filter.mp hy).2⟩
    exact fun a ha => (card_le_card (filter_subset_filter (G.Adj a) st)).trans
      (mem_filter.mp ha).2
  have rem : cut G (B \ X) A ≤ cut G Y L + (B \ X).card * 2 := by
    have eq : cut G Y L = ∑ y ∈ B \ X, if 3 ≤ deg G A y then deg G L y else 0 := by
      unfold cut Y
      rw [sum_filter]
    rw [eq, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    split
    · exact cap y hy
    · omega
  rw [cut_add G dy] at col
  have other : cut G X R ≤ R.card * X.card := by
    rw [cut_comm]
    exact cut_le G fun x _ => deg_le G _ _
  have bound : L.card * 2 + R.card * X.card ≤ A.card * max 2 X.card := by
    rw [← u,card_union_of_disjoint d,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
      (Nat.mul_le_mul_left _ (le_max_right _ _))
  have sp := cut_add G (disjoint_sdiff : Disjoint X (B \ X)) A
  rw [union_sdiff_of_subset xs] at sp
  have cp := cut_add_right G d X
  rw [u] at cp
  omega


/-- One vertex with an independent neighborhood of size nine suffices. -/
theorem star_ceiling (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G)
    (sv : Star G v) : G.edgeFinset.card ≤ 99 := by
  let A := N G v
  let B := univ.erase v \ A
  have ca : A.card = 9 := sv.size
  have ia : Indep G A := sv.ind
  have ab : Disjoint A B := disjoint_sdiff
  have va : ∀ a ∈ A, G.Adj v a := fun _ h => ((mem_nb G).mp h).2
  have vb : v ∉ B := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have no : ∀ b ∈ B, ¬ G.Adj v b := fun _ hb e =>
    (mem_sdiff.mp hb).2 ((mem_nb G).mpr ⟨mem_univ _, e⟩)
  have meet : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a :=
    fun b hb => saturate hα ia ca b (mem_sdiff.mp hb).2
  obtain ⟨c,split⟩ := split_vertex G v A B rfl rfl
  rw [cut_zero G ia, ca] at split
  have cb : B.card = 15 := by omega
  let X := B.filter fun x => 3 ≤ deg G A x ∧ ∀ y ∈ B, ¬ G.Adj x y
  let Y := B \ X
  have xs : X ⊆ B := filter_subset _ _
  have ys : Y ⊆ B := sdiff_subset
  have dis : Disjoint X Y := disjoint_sdiff
  have u : X ∪ Y = B := union_sdiff_of_subset xs
  have cc : X.card + Y.card = 15 := by rw [← card_union_of_disjoint dis,u,cb]
  have iso : ∀ x ∈ X, ∀ y ∈ B, ¬ G.Adj x y := fun _ hx => (mem_filter.mp hx).2.2
  have ind (Z : VS) (zs : Z ⊆ B) (hi : Indep G Z) : Z.card ≤ 8 := by
    have vz : v ∉ Z := fun h => vb (zs h)
    have le := hα (insert v Z) (by
      intro x hx y hy
      simp only [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp
      · exact no _ (zs hy)
      · exact fun e => no _ (zs hx) e.symm
      · exact hi _ hx _ hy)
    rw [card_insert_of_notMem vz] at le
    omega
  have ix : Indep G X := fun x hx y hy => iso x hx y (xs hy)
  have cx : X.card ≤ 6 := by
    have := ind X xs ix
    by_contra! big
    have clique : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → G.Adj i j := by
      intro i hi j hj ne
      by_contra noij
      have ps : ({i,j} : VS) ⊆ Y := insert_subset hi (singleton_subset_iff.mpr hj)
      have pi : Indep G {i,j} := by
        intro a ha b hb
        simp only [mem_insert,mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · simp
        · exact noij
        · exact fun e => noij e.symm
        · simp
      have h := ind (X ∪ {i,j}) (union_subset xs (ps.trans ys)) (by
        intro a ha b hb
        rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
        · exact ix _ ha _ hb
        · exact iso _ ha _ (ys (ps hb))
        · exact fun e => iso _ hb _ (ys (ps ha)) e.symm
        · exact pi _ ha _ hb)
      rw [card_union_of_disjoint (dis.mono_right ps),card_pair ne] at h
      omega
    have := size_limit hn clique
    omega
  have live (x) (hx : x ∈ Y) (k : 3 ≤ deg G A x) : ∃ y ∈ B, G.Adj x y := by
    by_contra! h
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ys hx, k, h⟩)

  choose! f mf ef using meet
  have m : Marked G v A B f := ⟨va,vb,ab,mf,ef,hn⟩
  have b := m.cross X xs (fun _ h => (mem_filter.mp h).2.1) live
  rw [ca] at b
  have m' : Marked G v A Y f := ⟨va,fun h => vb (ys h),ab.mono_right ys,
    fun y hy => mf y (ys hy),fun y hy => ef y (ys hy),hn⟩
  have inner := m'.sparse
  have t : cut G B B = cut G Y Y := by
    have e := cut_split G dis
    rw [u, cut_zero G ix, cut_zero G (fun x hx y hy => iso x hx y (ys hy))] at e
    simpa using e
  change cut G B A ≤ 9 * max 2 X.card + Y.card * 2 at b
  omega

end OffDiagOdd.C7
