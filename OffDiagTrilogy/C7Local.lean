module

public import OffDiagTrilogy.C7Core
public import OffDiagTrilogy.C7Triangles

@[expose] public section

/-!
# A local bound for the sum of neighbor degrees

Here A is the neighborhood of v, and B consists of vertices at distance
two. Write n = |A|. The neighbor degree sum is n + 2 e(A) + e(A,B).
Outside the degree-nine star case, `Layer.estimate` bounds this sum by
n² - 13 n + 109.

* A five-cycle in A is isolated within A. In its absence we sharpen the
  edge bound by deleting vertices of degree at most two and isolated
  four-cliques.
* For the sets P and X returned by `Fan.peel`, P has no edges to A ∖ P
  and every vertex of X is isolated in B. Thus X together with v leaves
  room for at most 8 - |X| more independent vertices in B.
* `Layer.pack` converts this independence bound to a size bound. When P
  is large, the same argument also counts a second incidence on a row.
* `Dense.sides` bounds the contribution of P and X. The final arithmetic
  uses the integral bounds on the number of rows and the supporting
  lines of the quadratic.
-/

namespace OffDiagOdd.C7
open SimpleGraph Finset
variable {G : Graph} [DecidableRel G.Adj] {A B C H P X R : VS} {v x y z a b c d e : V}

lemma trivial_cut (G : Graph) [DecidableRel G.Adj] (A : VS) :
    cut G A A ≤ A.card * (A.card-1) :=
  cut_le G fun _ h => Nat.le_sub_one_of_lt (deg_lt G h)

omit [DecidableRel G.Adj] in
lemma Fan.inside (f : Fan G v A B) (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (nd : [x,a,b,c,d,e].Nodup) : False :=
  f.path hx (f.root _ ha).ne.symm (f.root _ hb).ne.symm (f.root _ hc).ne.symm
    (f.root _ hd).ne.symm he xa ab bc cd de nd

def Pent (G : Graph) (A : VS) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, ∃ e ∈ A,
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a ∧ [a,b,c,d,e].Nodup

/-- In the neighborhood, a five-cycle cannot have any edges to the rest. -/
lemma Fan.pent (f : Fan G v A B) (h : Pent G A) :
    ∃ T ⊆ A, T.card = 5 ∧ cut G T (A \ T) = 0 := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,ab,bc,cd,de,ea,nd⟩ := h
  let T : VS := {a,b,c,d,e}
  have sub : T ⊆ A := by simp [T,insert_subset_iff,ha,hb,hc,hd,he]
  have t := nd
  simp at t
  refine ⟨T,sub,by simp [T,t.1.1,t.1.2.1,t.1.2.2.1,t.1.2.2.2,t.2.1.1,t.2.1.2.1,
    t.2.1.2.2,t.2.2.1.1,t.2.2.1.2,t.2.2.2],cut_zero G ?_⟩
  intro u hu x hx ux
  obtain ⟨xx,o⟩ := mem_sdiff.mp hx
  simp [T] at hu o
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact f.inside xx ha hb hc hd he ux.symm ab bc cd de (by simp; grind)
  · exact f.inside xx hb hc hd he ha ux.symm bc cd de ea (by simp; grind)
  · exact f.inside xx hc hd he ha hb ux.symm cd de ea ab (by simp; grind)
  · exact f.inside xx hd he ha hb hc ux.symm de ea ab bc (by simp; grind)
  · exact f.inside xx he ha hb hc hd ux.symm ea ab bc cd (by simp; grind)

lemma four_full (h : A.card = 4) (big : 12 ≤ cut G A A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b := by
  intro a ha b hb ne
  by_contra no
  have k : deg G A a ≤ 2 := by
    have ss : nb G A a ⊆ (A.erase a).erase b := by
      intro x hx
      obtain ⟨hx,ax⟩ := (mem_nb G).mp hx
      exact mem_erase.mpr ⟨fun e => no (e ▸ ax),mem_erase.mpr ⟨ax.ne.symm,hx⟩⟩
    have := card_le_card ss
    rwa [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,h] at this
  have l := trivial_cut G (A.erase a)
  rw [card_erase_of_mem ha,h] at l
  have := erase_cut G ha
  omega

lemma cut_even (G : Graph) [DecidableRel G.Adj] (S : VS) : Even (cut G S S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h,cut]
    rw [erase_cut G ha]
    exact (ih _ (erase_ssubset ha)).add (even_two_mul _)

lemma Fan.no_pent (f : Fan G v A B) (h : ¬ Pent G A) (big : 5 ≤ A.card) :
    cut G A A + 6 ≤ 4 * A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases md : ∀ a ∈ A, 3 ≤ deg G A a
    · have stop {a b c d : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
          (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (nd : [a,b,c,d].Nodup) :
          ∀ e ∈ A, G.Adj d e → e = a ∨ e = b ∨ e = c := by
        intro e he de
        by_contra! out
        have ed := de.ne.symm
        have nd' : [a,b,c,d,e].Nodup := by simp at nd ⊢; grind
        have na : ¬ G.Adj e a := fun ea => h ⟨a,ha,b,hb,c,hc,d,hd,e,he,ab,bc,cd,de,ea,nd'⟩
        have trap {u w x y z : V} (hu : u ∈ A) (hw : w ∈ A) (hx : x ∈ A) (hy : y ∈ A)
            (hz : z ∈ A) (uw : G.Adj u w) (wx : G.Adj w x) (xy : G.Adj x y) (yz : G.Adj y z)
            (n : ¬ G.Adj z u) (t : [u,w,x,y,z].Nodup) (p q : V) :
            ∃ i ∈ ({w,x,y} : VS), G.Adj z i ∧ i ≠ p ∧ i ≠ q := by
          obtain ⟨i,hi,zi,ip,iq⟩ := pick3 (md z hz) p q
          refine ⟨i,?_,zi,ip,iq⟩
          by_contra no
          have iu : i ≠ u := fun eq => n (eq ▸ zi)
          have := zi.ne
          apply f.inside hu hw hx hy hz hi uw wx xy yz zi
          simp at no t ⊢
          grind
        have t := nd'
        simp at t
        obtain ⟨i,hi,ei,ic,id⟩ := trap ha hb hc hd he ab bc cd de na nd' c d
        have ib : i = b := by simp at hi; grind
        subst i
        obtain ⟨j,hj,aj,jb,jd⟩ := trap he hd hc hb ha de.symm cd.symm bc.symm ab.symm
          (fun z => na z.symm) (by simp; grind) b d
        have jc : j = c := by simp at hj; grind
        subst j
        exact h ⟨a,ha,b,hb,e,he,d,hd,c,hc,ab,ei.symm,de.symm,cd.symm,aj.symm,by simp; grind⟩
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      obtain ⟨b,hb,ab,_,_⟩ := pick3 (md a ha) a a
      obtain ⟨c,hc,bc,ca,_⟩ := pick3 (md b hb) a a
      obtain ⟨d,hd,cd,da,db⟩ := pick3 (md c hc) a b
      have t : [a,b,c,d].Nodup := by simp [ab.ne,bc.ne,cd.ne,ca.symm,da.symm,db.symm]
      have s := stop ha hb hc hd ab bc cd t
      obtain ⟨e,he,de,eb,ec⟩ := pick3 (md d hd) b c
      have ea : e = a := (s e he de).resolve_right (not_or.mpr ⟨eb,ec⟩)
      subst e
      let T : VS := {a,b,c,d}
      have sub : T ⊆ A := by simp [T,insert_subset_iff,ha,hb,hc,hd]
      have ct : T.card = 4 := by simp [T,ab.ne,bc.ne,cd.ne,ca.symm,da.symm,db.symm]
      have t1 := stop hb hc hd ha bc cd de (by simp at t ⊢; grind)
      have t2 := stop hc hd ha hb cd de ab (by simp at t ⊢; grind)
      have t3 := stop hd ha hb hc de ab bc (by simp at t ⊢; grind)
      have z : cut G T (A \ T) = 0 := by
        apply cut_zero
        intro u hu w hw uw
        obtain ⟨wa,wo⟩ := mem_sdiff.mp hw
        simp [T] at hu wo
        rcases hu with rfl|rfl|rfl|rfl
        · have := t1 w wa uw; grind
        · have := t2 w wa uw; grind
        · have := t3 w wa uw; grind
        · have := s w wa uw; grind
      have sp := cut_split G (disjoint_sdiff : Disjoint T (A \ T))
      rw [union_sdiff_of_subset sub,z] at sp
      have l := trivial_cut G T
      rw [ct] at l
      have := card_sdiff_add_card_eq_card sub
      by_cases small : (A \ T).card ≤ 3
      · have le := trivial_cut G (A \ T)
        have t4 : (A \ T).card * ((A \ T).card-1) ≤ 2*(A \ T).card :=
          by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have le := (f.sub (show A \ T ⊆ A from sdiff_subset) (Subset.refl _)).sparse
      have tight : 5 ≤ (A \ T).card ∨ (A \ T).card = 4 := by omega
      rcases tight with m|m
      · have r := ih _ (show A \ T ⊂ A from ⟨sdiff_subset,fun l =>
          (mem_sdiff.mp (l ha)).2 (by simp [T])⟩) (f.sub sdiff_subset (Subset.refl _)) (by
            rintro ⟨a,aa,b,bb,c,cc,d,dd,e,ee,k⟩
            exact h ⟨a,sdiff_subset aa,b,sdiff_subset bb,c,sdiff_subset cc,d,sdiff_subset dd,e,
              sdiff_subset ee,k⟩) m
        omega
      have l' := trivial_cut G (A \ T)
      rw [m] at l'
      omega
    push Not at md
    obtain ⟨a,ha,k⟩ := md
    have sp := erase_cut G ha
    have c := card_erase_of_mem ha
    by_cases m : 5 ≤ (A.erase a).card
    · have r := ih _ (erase_ssubset ha) (f.sub (erase_subset _ _) (Subset.refl _)) (by
        rintro ⟨a,aa,b,bb,c,cc,d,dd,e,ee,k⟩
        exact h ⟨a,(mem_erase.mp aa).2,b,(mem_erase.mp bb).2,c,(mem_erase.mp cc).2,
          d,(mem_erase.mp dd).2,e,(mem_erase.mp ee).2,k⟩) m
      omega
    have n : (A.erase a).card = 4 := by omega
    have l := trivial_cut G (A.erase a)
    rw [n] at l
    by_contra! bad
    have ev : Even (cut G (A.erase a) (A.erase a)) := by
      exact cut_even G _
    obtain ⟨q,qh⟩ := ev
    have full := four_full (G := G) n (by omega)
    have two : 2 ≤ deg G A a := by omega
    obtain ⟨b,hb,ab,_⟩ := pick2 two a
    obtain ⟨d,hd,ad,db⟩ := pick2 two b
    have bb := mem_erase.mpr ⟨ab.ne.symm,hb⟩
    have dd := mem_erase.mpr ⟨ad.ne.symm,hd⟩
    obtain ⟨i,hi,io⟩ := other_vertex (show ({b,d} : VS).card < (A.erase a).card by
      rw [card_pair db.symm,n]; decide)
    obtain ⟨j,hj,jo⟩ := other_vertex (show ({i,b,d} : VS).card < (A.erase a).card by
      rw [card_insert_of_notMem io,card_pair db.symm,n]; decide)
    simp at io jo
    have bi := full _ bb _ hi (Ne.symm io.1)
    have ij := full _ hi _ hj (Ne.symm jo.1)
    have jd := full _ hj _ dd jo.2.2
    exact h ⟨a,ha,b,hb,i,(mem_erase.mp hi).2,j,(mem_erase.mp hj).2,d,hd,ab,bi,ij,jd,ad.symm,
      by simp at hi hj ⊢; have := ab.ne; have := ad.ne; grind⟩

lemma Fan.sharp (f : Fan G v A B) (small : A.card ≤ 9) (big : 6 ≤ A.card) :
    cut G A A ≤ 20 + (A.card-5) * (A.card-6) := by
  by_cases h : Pent G A
  · obtain ⟨T,ts,ct,z⟩ := f.pent h
    have sp := cut_split G (disjoint_sdiff : Disjoint T (A \ T))
    rw [union_sdiff_of_subset ts,z] at sp
    have u := trivial_cut G T
    rw [ct] at u
    have w := trivial_cut G (A \ T)
    rw [card_sdiff_of_subset ts,ct,Nat.sub_sub,show 5+1 = (6 : ℕ) from rfl] at w
    omega
  have n := f.no_pent h (by omega)
  interval_cases A.card <;> omega

lemma Fan.single (f : Fan G v A B) (sub : C ⊆ A) (h : Pent G C) (sz : C.card = 5)
    (hx : x ∈ B) (ha : a ∈ C) (xa : G.Adj x a) : deg G A x ≤ 1 := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,m,hm,ij,jk,kl,lm,mi,t⟩ := h
  have cover : ({i,j,k,l,m} : VS) = C := by
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj,hk,hl,hm]) ?_
    simp at t
    simp [sz,t.1.1,t.1.2.1,t.1.2.2.1,t.1.2.2.2,t.2.1.1,t.2.1.2.1,t.2.1.2.2,t.2.2.1.1,t.2.2.1.2,t.2.2.2]
  by_contra! big
  obtain ⟨b,hb,xb,ba⟩ := pick2 big a
  have aux {p q r s u : V} (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) (hu : u ∈ C)
      (pq : G.Adj p q) (qr : G.Adj q r) (rs : G.Adj r s) (su : G.Adj s u)
      (up : G.Adj u p) (nd : [p,q,r,s,u].Nodup) (xp : G.Adj x p) (bp : b ≠ p) : False := by
    have nv (z) (hz : z ∈ C) := (f.root _ (sub hz)).ne.symm
    have xp' := apart f.dis (sub hp) hx
    have xq := apart f.dis (sub hq) hx
    have xr := apart f.dis (sub hr) hx
    have xs := apart f.dis (sub hs) hx
    have xu := apart f.dis (sub hu) hx
    have bx := xb.ne.symm
    simp at nd
    by_cases br : b = r
    · subst b
      exact f.path (sub hq) (nv _ hr) (f.ne hx) (nv _ hp) (nv _ hu)
        (sub hs) qr xb.symm xp up.symm su.symm (by simp; grind)
    by_cases bs : b = s
    · subst b
      exact f.path (sub hu) (nv _ hs) (f.ne hx) (nv _ hp) (nv _ hq) (sub hr)
        su.symm xb.symm xp pq qr (by simp; grind)
    by_cases bq : b = q
    · subst b
      exact f.path (sub hq) (f.ne hx) (nv _ hp) (nv _ hu) (nv _ hs) (sub hr)
        xb.symm xp up.symm su.symm rs.symm (by simp; grind)
    exact f.path hb (f.ne hx) (nv _ hp) (nv _ hq) (nv _ hr) (sub hs)
      xb.symm xp pq qr rs (by simp; grind)
  rw [← cover] at ha
  simp at ha t
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact aux hi hj hk hl hm ij jk kl lm mi (by simp; grind) xa ba
  · exact aux hj hk hl hm hi jk kl lm mi ij (by simp; grind) xa ba
  · exact aux hk hl hm hi hj kl lm mi ij jk (by simp; grind) xa ba
  · exact aux hl hm hi hj hk lm mi ij jk kl (by simp; grind) xa ba
  · exact aux hm hi hj hk hl mi ij jk kl lm (by simp; grind) xa ba

/-- Vertices in the second layer, with no edges to the root. -/
structure Layer (G : Graph) (v : V) (A B : VS) extends Fan G v A B where
  far : ∀ x ∈ B, ¬ G.Adj v x
  meet : ∀ x ∈ B, ∃ a ∈ A, G.Adj x a

omit [DecidableRel G.Adj] in
lemma Layer.restrict (f : Layer G v A B) (s : C ⊆ B) : Layer G v A C :=
  ⟨f.sub (Subset.refl _) s,fun _ h => f.far _ (s h),fun _ h => f.meet _ (s h)⟩

lemma Layer.single_of_md (f : Layer G v A B) (md : ∀ x ∈ B, 3 ≤ deg G B x)
    (hx : x ∈ B) : deg G A x ≤ 1 := by
  obtain ⟨a,ha,xa,_,_⟩ := pick3 (md _ hx) x x
  obtain ⟨b,hb,ab,bx,_⟩ := pick3 (md _ ha) x x
  obtain ⟨c,hc,bc,cx,ca⟩ := pick3 (md _ hb) x a
  choose! g mg eg using f.meet
  have all (i) (hi : i ∈ A) (xi : G.Adj x i) : i = g c := by
    let h := Function.update g x i
    have m : Marked G v A B h := by
      refine ⟨f.root,f.out,f.dis,?_,?_,f.no⟩
      · intro u hu
        by_cases e : u = x
        · simpa [h,e] using hi
        simpa [h,e] using mg u hu
      intro u hu
      by_cases e : u = x
      · simpa [h,e] using xi
      simpa [h,e] using eg u hu
    simpa [h,cx] using m.three hx ha hb hc xa ab bc bx.symm cx.symm ca.symm
  apply card_le_one.mpr
  intro i hi j hj
  exact (all i ((mem_nb G).mp hi).1 ((mem_nb G).mp hi).2).trans
    (all j ((mem_nb G).mp hj).1 ((mem_nb G).mp hj).2).symm

def toll (G : Graph) [DecidableRel G.Adj] (A : VS) (x : V) :=
  if 2 ≤ deg G A x then 2 else 1

/-- Greedily take one independent vertex and remove its closed neighborhood.
The deleted weight is at most five. A vertex of degree at most two
suffices unless the minimum degree is three or more. In that case every
weight is one and the maximum degree is at most four. -/
lemma Layer.pack (f : Layer G v A B) (k : ℕ) (cap : ∀ I ⊆ B, Indep G I → I.card ≤ k)
    (w : V → ℕ) (pos : ∀ x, 1 ≤ w x) (low : ∀ x ∈ B, w x ≤ toll G A x)
    (separate : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → w x + w y ≤ 3) :
    ∑ x ∈ B, w x ≤ 5*k := by
  induction B using Finset.strongInductionOn generalizing k with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have ex : ∃ x ∈ B, w x + ∑ y ∈ nb G B x, w y ≤ 5 := by
      by_cases md : ∀ x ∈ B, 3 ≤ deg G B x
      · choose! g mg eg using f.meet
        have m : Marked G v A B g := ⟨f.root,f.out,f.dis,mg,eg,f.no⟩
        have one (x) (hx : x ∈ B) : w x ≤ 1 :=
          (low _ hx).trans (by simp [toll,show ¬ 2 ≤ deg G A x from
            Nat.not_le.mpr (Nat.lt_succ_of_le (f.single_of_md md hx))])
        have le : ∑ y ∈ nb G B a, w y ≤ deg G B a := by
          simpa [deg] using (sum_le_sum (s := nb G B a) fun y hy => one y ((mem_nb G).mp hy).1)
        exact ⟨a,ha,by have := one a ha; have := m.max_four md a ha; omega⟩
      push Not at md
      obtain ⟨x,hx,t⟩ := md
      refine ⟨x,hx,?_⟩
      have cap' : ∑ y ∈ nb G B x, w y ≤ deg G B x * (3-w x) := by
        rw [deg,← smul_eq_mul,← sum_const]
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hy,xy⟩ := (mem_nb G).mp hy
        have := separate x hx y hy xy
        omega
      have wp := pos x
      have wx : w x ≤ 2 := (low _ hx).trans (by unfold toll; split <;> decide)
      have := Nat.mul_le_mul_right (3-w x) (show deg G B x ≤ 2 by omega)
      omega
    obtain ⟨x,hx,l⟩ := ex
    let S := insert x (nb G B x)
    have xs : x ∈ S := mem_insert_self _ _
    have sub : S ⊆ B := insert_subset hx (filter_subset _ _)
    have t := ih _ (show B \ S ⊂ B from ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 xs⟩)
      (f.restrict sdiff_subset) (k-1) (by
        intro I s hi
        have out (y) (hy : y ∈ I) : ¬ G.Adj x y :=
          fun xy => (mem_sdiff.mp (s hy)).2 (mem_insert_of_mem
            ((mem_nb G).mpr ⟨(mem_sdiff.mp (s hy)).1,xy⟩))
        have n : x ∉ I := fun h => (mem_sdiff.mp (s h)).2 xs
        have u := cap (insert x I) (insert_subset hx (s.trans sdiff_subset)) (by
          intro i h j h'
          rcases mem_insert.mp h with rfl|hh <;> rcases mem_insert.mp h' with rfl|h'
          · simp
          · exact out _ h'
          · exact fun e => out _ hh e.symm
          exact hi _ hh _ h')
        rw [card_insert_of_notMem n] at u
        omega) (fun _ h => low _ (sdiff_subset h))
        (fun _ h _ h' => separate _ (sdiff_subset h) _ (sdiff_subset h'))
    have eq := sum_union (f := w) (disjoint_sdiff : Disjoint S (B \ S))
    have z : ∑ y ∈ S, w y = w x + ∑ y ∈ nb G B x, w y :=
      sum_insert (by simp [mem_nb])
    rw [union_sdiff_of_subset sub,z] at eq
    have := cap {x} (singleton_subset_iff.mpr hx) (by simp [Indep])
    rw [card_singleton] at this
    omega

def Isol (G : Graph) (B X : VS) : Prop := ∀ x ∈ X, ∀ y ∈ B, ¬ G.Adj x y

omit [DecidableRel G.Adj] in
lemma Layer.allowance (f : Layer G v A B) (hα : Alpha G) (s : X ⊆ B) (iso : Isol G B X) :
    X.card ≤ 8 ∧ ∀ I ⊆ B \ X, Indep G I → I.card ≤ 8-X.card := by
  have cap (I) (sub : I ⊆ B \ X) (hi : Indep G I) : X.card + I.card ≤ 8 := by
    have u := union_subset s (sub.trans sdiff_subset)
    have st : Indep G (X ∪ I) := by
      intro i h j k
      rcases mem_union.mp h with h|h
      · exact iso i h j (u k)
      rcases mem_union.mp k with k|k
      · exact fun e => iso j k i (sdiff_subset (sub h)) e.symm
      exact hi i h j k
    have t := hα (insert v (X ∪ I)) (by
      intro i h j k
      rcases mem_insert.mp h with rfl|hh <;> rcases mem_insert.mp k with rfl|k
      · simp
      · exact f.far _ (u k)
      · exact fun e => f.far _ (u hh) e.symm
      exact st _ hh _ k)
    rw [card_insert_of_notMem (fun h => f.out (u h)),
      card_union_of_disjoint (disjoint_sdiff.mono_right sub)] at t
    omega
  exact ⟨by simpa using cap ∅ (empty_subset _) (by simp [Indep]),
    fun I sub hi => by have := cap I sub hi; omega⟩

lemma Layer.budget (f : Layer G v A B) (hα : Alpha G) (s : X ⊆ B) (iso : Isol G B X) :
    X.card ≤ 8 ∧ (B \ X).card ≤ 5*(8-X.card) := by
  obtain ⟨k,cap⟩ := f.allowance hα s iso
  refine ⟨k,?_⟩
  simpa using (f.restrict (show B \ X ⊆ B from sdiff_subset)).pack _ cap
    (fun _ => 1) (fun _ => le_rfl) (by intros; unfold toll; split <;> decide) (by intros; decide)

/-- With eight isolated rows and eight columns, 62 incidences would
give a column meeting all rows. Saturation of the independent nine-set
then marks all remaining vertices. Two of them could be added to A. -/
lemma Layer.exhaust (f : Layer G v A B) (hα : Alpha G) (s : X ⊆ B) (iso : Isol G B X)
    (ind : Indep G A) (closed : ∀ z ∈ univ \ (A ∪ insert v B), ∀ a ∈ A, ¬ G.Adj z a)
    (full : X.card = 8) (size : A.card = 8) :
    cut G B A ≤ 61 := by
  obtain ⟨_,c⟩ := f.budget hα s iso
  have := card_sdiff_add_card_eq_card s
  have eq : X = B := eq_of_subset_of_card_le s (by omega)
  subst X
  by_contra! big
  have hit : ∃ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    by_contra! n
    have t : cut G A B ≤ A.card * 7 := by
      apply cut_le
      intro a ha
      obtain ⟨b,hb,ab⟩ := n a ha
      have l := card_lt_card (show nb G B a ⊂ B from
        ⟨filter_subset _ _,fun ss => ab ((mem_nb G).mp (ss hb)).2⟩)
      change deg G B a < B.card at l
      omega
    rw [cut_comm] at t
    omega
  obtain ⟨a,ha,all⟩ := hit
  let I := insert v B
  have ci : I.card = 9 := by unfold I; rw [card_insert_of_notMem f.out,full]
  have ii : Indep G I := by
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|hh <;> rcases mem_insert.mp hj with rfl|hj
    · simp
    · exact f.far _ hj
    · exact fun e => f.far _ hh e.symm
    exact iso _ hh _ hj
  have dis : Disjoint A I := disjoint_left.mpr fun b hb h => by
    rcases mem_insert.mp h with rfl|h
    · exact (f.root _ hb).ne rfl
    exact disjoint_left.mp f.dis hb h
  let Z := univ \ (A ∪ I)
  have cz : Z.card = 8 := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis,ci,size,
      card_univ,Fintype.card_fin]
  have meet (z) (hz : z ∈ Z) := saturate hα ii ci z
    (fun h => (mem_sdiff.mp hz).2 (mem_union_right _ h))
  choose! g mg eg using meet
  have m : Marked G a I Z g := by
    refine ⟨?_,fun h => (mem_sdiff.mp h).2 (mem_union_left _ ha),
      (disjoint_sdiff.mono_left subset_union_right),mg,eg,f.no⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact (f.root _ ha).symm
    exact all _ hi
  have pair : ∃ z ∈ Z, ∃ w ∈ Z, z ≠ w ∧ ¬ G.Adj z w := by
    by_contra! n
    have := size_limit f.no n
    omega
  obtain ⟨z,hz,w,hw,zw,no⟩ := pair
  have t := hα ({z,w} ∪ A) (by
    intro i hi j hj
    simp only [mem_union,mem_insert,mem_singleton] at hi hj
    rcases hi with (rfl|rfl)|hi <;> rcases hj with (rfl|rfl)|hj
    · simp
    · exact no
    · exact closed _ hz _ hj
    · exact fun e => no e.symm
    · simp
    · exact closed _ hw _ hj
    · exact fun e => closed _ hz _ hi e.symm
    · exact fun e => closed _ hw _ hi e.symm
    exact ind _ hi _ hj)
  have d : Disjoint {z,w} A := by
    have zz : z ∉ A := fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h)
    have ww : w ∉ A := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    simp [zz,ww]
  rw [card_union_of_disjoint d,card_pair zw] at t
  omega

lemma Dense.barrier (m : Dense G v P X) (f : Fan G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (ha : a ∈ P) (hx : x ∈ B) (xa : G.Adj x a) (hy : y ∈ B) (xy : G.Adj x y)
    (hb : b ∈ A) (yb : G.Adj y b) : b = a := by
  by_contra ne
  obtain ⟨z,hz,az,zx,zy⟩ := pick3 (m.many _ ha) x y
  exact no_shared f.no f.root f.out f.dis hx hy (t hz) zx.symm zy.symm xy (s ha) xa az.symm
    hb yb ne ((m.row _ hz).trans (mono_deg G s _))

lemma Dense.iso_two (m : Dense G v P X) (f : Layer G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (hx : x ∈ B) (two : 2 ≤ deg G P x) : ∀ y ∈ B, ¬ G.Adj x y := by
  intro y hy xy
  obtain ⟨b,hb,yb⟩ := f.meet _ hy
  obtain ⟨a,ha,xa,ab⟩ := pick2 two b
  exact ab (m.barrier f.toFan s t ha hx xa hy xy hb yb).symm

lemma Dense.closure (m : Dense G v P X) (f : Fan G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (ha : a ∈ P) (hb : b ∈ A) (ab : G.Adj a b) : b ∈ P := by
  obtain ⟨x,hx,ax,_,_⟩ := pick3 (m.many a ha) a a
  obtain ⟨c,hc,xc,ca,cb⟩ := pick3 (m.row x hx) a b
  obtain ⟨y,hy,cy,yx⟩ := pick2 (show 2 ≤ deg G X c from le_trans (by decide) (m.many _ hc)) x
  have lock := f.lock (t hx) (t hy) yx.symm (s ha) hb (s hc) ca.symm cb.symm ab ax.symm xc cy.symm
  by_contra out
  have sub : nb G P y ⊆ {a,c} := by
    intro i hi
    obtain ⟨hi,yi⟩ := (mem_nb G).mp hi
    have := lock ((mem_nb G).mpr ⟨s hi,yi⟩)
    simp at this ⊢
    grind
  have k := (m.row y hy).trans (card_le_card sub)
  rw [card_pair ca.symm] at k
  omega

/-- A row meeting a nonisolated column of P has exactly three neighbors
in P. At least three such rows meet any fixed edge of P. Larger rows
can use only isolated columns. -/
lemma Dense.sides (m : Dense G v P X) :
    Indep G P ∨ (cut G P P ≤ 2*P.card ∧
      (cut G X P ≤ 3*X.card ∨ (cut G P P ≤ 6 ∧
        cut G X P ≤ 9+(X.card-3)*(P.card-2)) ∨
        cut G X P ≤ 9+(X.card-3)*(P.card-4))) := by
  by_cases ind : Indep G P
  · exact .inl ind
  unfold Indep at ind
  push Not at ind
  obtain ⟨a,ha,b,hb,ab⟩ := ind
  have cl {x i j : V} (hx : x ∈ X) (hi : i ∈ P) (xi : G.Adj x i) (hj : j ∈ P)
      (ij : G.Adj i j) := m.closed hx hi xi (le_trans (by decide) (m.many _ hi)) hi xi hj ij
  have cap (i) (hi : i ∈ P) : deg G P i ≤ 2 := by
    obtain ⟨x,hx,ix,_,_⟩ := pick3 (m.many i hi) i i
    by_contra! big
    obtain ⟨j,hj,ij,_,_⟩ := pick3 big i i
    have h := cl hx hi ix.symm hj ij
    have lt := card_lt_card (show nb G P i ⊂ nb G P x from
      ⟨fun k hk => (mem_nb G).mpr ⟨((mem_nb G).mp hk).1,
        (cl hx hi ix.symm ((mem_nb G).mp hk).1 ((mem_nb G).mp hk).2).1⟩,
        fun ss => ((mem_nb G).mp (ss ((mem_nb G).mpr ⟨hi,ix.symm⟩))).2.ne rfl⟩)
    change deg G P i < deg G P x at lt
    omega
  right
  refine ⟨by rw [mul_comm]; exact cut_le G cap,?_⟩
  let R := P.filter fun i => ∃ j ∈ P, G.Adj i j
  have rs : R ⊆ P := filter_subset _ _
  have two : 2 ≤ R.card := by
    have s : ({a,b} : VS) ⊆ R := insert_subset (mem_filter.mpr ⟨ha,b,hb,ab⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,a,ha,ab.symm⟩))
    simpa [card_pair ab.ne] using card_le_card s
  have small : cut G P P ≤ R.card*2 := by
    have eq := cut_add G (disjoint_sdiff : Disjoint R (P \ R)) P
    rw [union_sdiff_of_subset rs,cut_zero G (show ∀ i ∈ P \ R, ∀ j ∈ P, ¬ G.Adj i j from
      fun i hi j hj e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,j,hj,e⟩))] at eq
    simpa [eq] using (cut_le G (S := R) fun i hi => cap i (rs hi))
  have row (x) (hx : x ∈ X) : deg G P x ≤ max 3 (P.card-R.card) := by
    by_cases l : ∃ i ∈ R, G.Adj x i
    · obtain ⟨i,hi,xi⟩ := l
      obtain ⟨hi,j,hj,ij⟩ := mem_filter.mp hi
      rw [(cl hx hi xi hj ij).2]
      exact le_max_left _ _
    push Not at l
    refine le_trans (b := (P \ R).card) (card_le_card ?_) ?_
    · intro i hi
      exact mem_sdiff.mpr ⟨((mem_nb G).mp hi).1,fun k => l _ k ((mem_nb G).mp hi).2⟩
    rw [card_sdiff_of_subset rs]
    exact le_max_right _ _
  by_cases k : P.card-R.card ≤ 3
  · left
    rw [mul_comm]
    exact cut_le G fun i h => (row i h).trans (max_le le_rfl k)
  obtain ⟨T,ts,ct⟩ := exists_subset_card_eq (m.many a ha)
  have tx : T ⊆ X := ts.trans (filter_subset _ _)
  have u := cut_add G (disjoint_sdiff : Disjoint T (X \ T)) P
  rw [union_sdiff_of_subset tx] at u
  have l := cut_le G (S := T) (T := P) (k := 3) fun x hx =>
    (cl (tx hx) ha ((mem_nb G).mp (ts hx)).2.symm hb ab).2.le
  have z := cut_le G (S := X \ T) fun x hx => row x (sdiff_subset hx)
  rw [card_sdiff_of_subset tx,ct,max_eq_right (by omega)] at z
  rw [ct] at l
  right
  by_cases r : R.card ≤ 3
  · have := Nat.mul_le_mul_left (X.card-3) (show P.card-R.card ≤ P.card-2 by omega)
    exact .inl ⟨by omega,by omega⟩
  have := Nat.mul_le_mul_left (X.card-3) (show P.card-R.card ≤ P.card-4 by omega)
  exact .inr (by omega)

def isolated (G : Graph) [DecidableRel G.Adj] (B : VS) :=
  B.filter fun x => ∀ y ∈ B, ¬ G.Adj x y

lemma Dense.low_rows (m : Dense G v P X) (f : Layer G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (x) (hx : x ∈ B \ isolated G B) : deg G P x ≤ 1 := by
  by_contra! two
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
    m.iso_two f s t (mem_sdiff.mp hx).1 two⟩)

lemma Dense.narrow (m : Dense G v P X) (f : Layer G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (hα : Alpha G) (r : (A \ P).card ≤ 1) :
    cut G (B \ isolated G B) A ≤ 5*(8-(isolated G B).card) := by
  let Z := isolated G B
  have zs : Z ⊆ B := filter_subset _ _
  have iso : Isol G B Z := fun _ h => (mem_filter.mp h).2
  have k := (f.allowance hα zs iso).2
  let Y := B \ Z
  have row (x) (_hx : x ∈ Y) : deg G A x = deg G P x + deg G (A \ P) x := by
    have l := deg_add G (disjoint_sdiff : Disjoint P (A \ P)) x
    rw [union_sdiff_of_subset s] at l
    exact l
  have le (x) (hx : x ∈ Y) : deg G A x ≤ 2 := by
    have := row x hx
    have := m.low_rows f s t x hx
    have := (deg_le G (A \ P) x).trans r
    omega
  have live := f.restrict (show Y ⊆ B from sdiff_subset)
  let w := fun x => max 1 (deg G A x)
  have h : ∑ x ∈ Y, w x ≤ 5*(8-Z.card) := by
    apply live.pack _ k _ (fun _ => le_max_left _ _)
    · intro x hx
      have := le _ hx
      unfold toll
      split <;> omega
    intro x hx y hy xy
    have lx := le x hx
    have ly := le y hy
    by_contra! big
    have := row x hx
    have := (deg_le G (A \ P) x).trans r
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb G P x).card from by
      change 0 < deg G P x; omega)
    obtain ⟨ha,xa⟩ := (mem_nb G).mp ha
    obtain ⟨b,hb,yb,ba⟩ := pick2 (show 2 ≤ deg G A y by omega) a
    exact ba (m.barrier f.toFan s t ha (sdiff_subset hx) xa (sdiff_subset hy) xy hb yb)
  exact (sum_le_sum (s := Y) fun x _ => le_max_right 1 (deg G A x)).trans h

lemma Dense.mixed (m : Dense G v P X) (f : Fan G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (hx : x ∈ B) (pos : 0 < deg G P x) (ha : a ∈ A \ P) (hb : b ∈ A \ P)
    (ab : G.Adj a b) : ¬ G.Adj x a := by
  intro xa
  obtain ⟨c,hc⟩ := card_pos.mp pos
  obtain ⟨hc,xc⟩ := (mem_nb G).mp hc
  obtain ⟨y,hy,cy,yx,_⟩ := pick3 (m.many _ hc) x x
  have ac := (apart (disjoint_sdiff : Disjoint P (A \ P)) hc ha).symm
  have bc := (apart (disjoint_sdiff : Disjoint P (A \ P)) hc hb).symm
  have l := f.lock hx (t hy) yx.symm (sdiff_subset ha) (sdiff_subset hb) (s hc)
    ac bc ab xa xc cy.symm
  obtain ⟨u,hu,yu,uc,_⟩ := pick3 (m.row _ hy) c c
  have ua := apart (disjoint_sdiff : Disjoint P (A \ P)) hu ha
  have ub := apart (disjoint_sdiff : Disjoint P (A \ P)) hu hb
  have := l ((mem_nb G).mpr ⟨s hu,yu⟩)
  simp [ua,ub,uc] at this

lemma Dense.small_rest (m : Dense G v P X) (f : Layer G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (hα : Alpha G) (closed : ∀ z ∈ univ \ (A ∪ insert v B), ∀ a ∈ A, ¬ G.Adj z a)
    (nostar : A = N G v) (no : ¬ Star G v)
    (pp : 7 ≤ P.card) (ind : Indep G P) (r : (A \ P).card ≤ 2)
    (size : A.card + B.card ≤ 24) :
    14*A.card + cut G A A + cut G B A ≤ A.card*A.card + 109 := by
  let Z := isolated G B
  let Y := B \ Z
  have zs : Z ⊆ B := filter_subset _ _
  have iso : Isol G B Z := fun _ h => (mem_filter.mp h).2
  obtain ⟨k,l⟩ := f.budget hα zs iso
  change Y.card ≤ _ at l
  have c := card_sdiff_add_card_eq_card zs
  change Y.card + Z.card = _ at c
  have q := card_sdiff_add_card_eq_card s
  have dis : Disjoint P (A \ P) := disjoint_sdiff
  have cr : cut G P (A \ P) = 0 := cut_zero G fun a ha b hb ab =>
    (mem_sdiff.mp hb).2 (m.closure f.toFan s t ha (sdiff_subset hb) ab)
  have split := cut_split G dis
  rw [union_sdiff_of_subset s,cr,cut_zero G ind] at split
  have eq := cut_add G (disjoint_sdiff : Disjoint Z (B \ Z)) A
  rw [union_sdiff_of_subset zs] at eq
  change cut G B A = cut G Z A + cut G Y A at eq
  by_cases ia : Indep G A
  · have ca := hα _ ia
    have d : A.card ≤ 8 := by
      by_contra! h
      apply no
      rw [nostar] at ia ca h
      exact ⟨by omega,ia⟩
    rw [cut_zero G ia]
    have one := m.narrow f s t hα (by omega)
    change cut G Y A ≤ 5*(8-Z.card) at one
    have w : cut G Z A ≤ Z.card * A.card := cut_le G fun _ _ => deg_le G _ _
    by_cases e : A.card = 7
    · rw [e] at w ⊢; omega
    have e : A.card = 8 := by omega
    by_cases z : Z.card = 8
    · have := f.exhaust hα zs iso ia closed z e
      rw [e]; omega
    rw [e] at w ⊢
    omega
  have rest : ¬ Indep G (A \ P) := by
    intro ir
    apply ia
    intro i hi j hj ij
    by_cases ip : i ∈ P
    · exact ind i ip j (m.closure f.toFan s t ip hj ij) ij
    by_cases jp : j ∈ P
    · exact ip (m.closure f.toFan s t jp hi ij.symm)
    exact ir _ (mem_sdiff.mpr ⟨hi,ip⟩) _ (mem_sdiff.mpr ⟨hj,jp⟩) ij
  unfold Indep at rest
  push Not at rest
  obtain ⟨a,ha,b,hb,ab⟩ := rest
  have pair : ({a,b} : VS) = A \ P := eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [card_pair ab.ne]; exact r)
  have two : (A \ P).card = 2 := by rw [← pair,card_pair ab.ne]
  have cp : P.card ≤ 8 := by
    have u := hα (insert a P) (by
      intro i hi j hj
      have out (z) (hz : z ∈ P) (za : G.Adj z a) := (mem_sdiff.mp ha).2
        (m.closure f.toFan s t hz (sdiff_subset ha) za)
      simp only [mem_insert] at hi hj
      rcases hi with rfl|hi <;> rcases hj with rfl|hj
      · simp
      · exact fun e => out _ hj e.symm
      · exact out _ hi
      exact ind _ hi _ hj)
    rw [card_insert_of_notMem (mem_sdiff.mp ha).2] at u
    omega
  have row (x) (hx : x ∈ B) : deg G A x ≤ 2 ∨ deg G A x = deg G P x := by
    have u := deg_add G dis x
    rw [union_sdiff_of_subset s] at u
    have := deg_le G (A \ P) x
    by_cases pos : 0 < deg G P x
    · have j := m.mixed f.toFan s t hx pos ha hb ab
      have k := m.mixed f.toFan s t hx pos hb ha ab.symm
      have z : deg G (A \ P) x = 0 := by rw [← pair]; simp [deg,nb,j,k]
      omega
    omega
  have w : cut G Z A ≤ Z.card * P.card := by
    apply cut_le
    intro x hx
    have := row x (zs hx)
    have := deg_le G P x
    omega
  have u : cut G Y A ≤ Y.card * 2 := by
    apply cut_le
    intro x hx
    have := row x (sdiff_subset hx)
    have := m.low_rows f s t _ hx
    omega
  have g := trivial_cut G (A \ P)
  rw [two] at g
  rcases (show P.card = 7 ∨ P.card = 8 by omega) with j|j
  · rw [j] at w; rw [show A.card = 9 by omega]; omega
  rw [j] at w; rw [show A.card = 10 by omega]; omega

lemma Dense.pent_rest (m : Dense G v P X) (f : Layer G v A B) (s : P ⊆ A) (t : X ⊆ B)
    (hα : Alpha G) (three : P.card = 3) (five : (A \ P).card = 5) (h : Pent G (A \ P)) :
    cut G B A ≤ 35 := by
  let Z := isolated G B
  have zs : Z ⊆ B := filter_subset _ _
  have iso : Isol G B Z := fun _ h => (mem_filter.mp h).2
  obtain ⟨k,l⟩ := f.budget hα zs iso
  have row (x) (hx : x ∈ B) : deg G A x ≤ 1 ∨ deg G A x = deg G P x := by
    by_cases hit : ∃ a ∈ A \ P, G.Adj x a
    · obtain ⟨a,ha,xa⟩ := hit
      exact .inl (f.single sdiff_subset h five hx ha xa)
    push Not at hit
    exact .inr (deg_of_closed G s fun a ha xa => by
      by_contra no; exact hit _ (mem_sdiff.mpr ⟨ha,no⟩) xa).symm
  have z : cut G Z A ≤ Z.card*3 := by
    apply cut_le
    intro x hx
    have := row x (zs hx)
    have := deg_le G P x
    omega
  have w : cut G (B \ Z) A ≤ (B \ Z).card * 1 := by
    apply cut_le
    intro x hx
    have := row x (sdiff_subset hx)
    have := m.low_rows f s t x hx
    omega
  have u := cut_add G (disjoint_sdiff : Disjoint Z (B \ Z)) A
  rw [union_sdiff_of_subset zs] at u
  have sub : X ⊆ Z := fun x hx => mem_filter.mpr ⟨t hx,
    m.iso_two f s t (t hx) (le_trans (by decide) (m.row _ hx))⟩
  have := card_le_card sub
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
  have := (m.many a ha).trans (deg_le G _ _)
  omega

lemma square_line (n a : ℕ) : 2*a*n ≤ n*n + a*a := by
  nlinarith [sq_nonneg ((n : ℤ) - a)]

/-- The incidence estimates below are linear once the number of isolated
rows (between three and eight) is fixed. -/
private lemma arithmetic (n p r x y c j e : ℕ)
    (nr : n = p+r) (lp : 3 ≤ p) (lx : 3 ≤ x) (ux : x ≤ 8)
    (size : n+x+y ≤ 24) (space : y ≤ 5*(8-x))
    (base : c ≤ 4*r) (two : r = 2 → c ≤ 5) (three : r = 3 → c ≤ 9) (four : r = 4 → c ≤ 14)
    (mid : p = 3 → r = 5 → c ≤ 17) (six : r = 6 → c ≤ 22)
    (sides : (j = 0 ∧ e ≤ x*p ∧ p ≤ 8 ∧ (p ≤ 6 ∨ 3 ≤ r)) ∨
      (j ≤ 2*p ∧ (e ≤ 3*x ∨ (j ≤ 6 ∧ e ≤ 9+(x-3)*(p-2)) ∨
        (4 ≤ p ∧ e ≤ 9+(x-3)*(p-4))))) :
    14*n + c + j + e + 2*y ≤ n*n + 109 := by
  have h6 := square_line n 6
  have h7 := square_line n 7
  have h8 := square_line n 8
  have h9 := square_line n 9
  have h10 := square_line n 10
  have h11 := square_line n 11
  have h12 := square_line n 12
  interval_cases x <;> norm_num at sides <;> omega

private lemma sparse_arith (n b c e : ℕ) (size : n+b ≤ 24)
    (l : c + 2*e ≤ 4*(n+b)) (k : c ≤ 4*n)
    (sharp : 6 ≤ n → n ≤ 9 → c ≤ 20+(n-5)*(n-6)) :
    14*n + c + e ≤ n*n + 109 := by
  by_cases t : n ≤ 6
  · have := square_line n 6
    omega
  by_cases u : 10 ≤ n
  · have := square_line n 10
    omega
  have := sharp (by omega) (by omega)
  interval_cases n <;> omega

theorem Layer.estimate (f : Layer G v A B) (hα : Alpha G)
    (closed : ∀ z ∈ univ \ (A ∪ insert v B), ∀ a ∈ A, ¬ G.Adj z a)
    (root : A = N G v) (no : ¬ Star G v) (size : A.card + B.card ≤ 24) :
    14*A.card + cut G A A + cut G B A ≤ A.card*A.card + 109 := by
  obtain ⟨P,s,X,t,m,bound⟩ := f.peel
  unfold weight at bound
  rcases P.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · have z : cut G X ∅ = 0 := cut_zero G (by simp)
    rw [z,show cut G ∅ ∅ = 0 by simp [cut],card_empty] at bound
    exact sparse_arith _ _ _ _ size (by omega) f.sparse (fun lo hi => f.sharp hi lo)
  have lx := (m.many a ha).trans (deg_le G _ _)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  have lp := (m.row x hx).trans (deg_le G _ _)
  have iso : Isol G B X := fun y hy => m.iso_two f s t (t hy)
    (le_trans (by decide) (m.row _ hy))
  obtain ⟨ux,space⟩ := f.budget hα t iso
  let R := A \ P
  have nr : A.card = P.card + R.card := by
    rw [add_comm]; exact (card_sdiff_add_card_eq_card s).symm
  have y := card_sdiff_add_card_eq_card t
  have sp := cut_split G (disjoint_sdiff : Disjoint P (A \ P))
  have z : cut G P R = 0 := cut_zero G fun i hi j hj ij => (mem_sdiff.mp hj).2
    (m.closure f.toFan s t hi (sdiff_subset hj) ij)
  change cut G P (A \ P) = 0 at z
  rw [union_sdiff_of_subset s,z] at sp
  change cut G A A = cut G P P + 2*0 + cut G R R at sp
  have fr : Fan G v R B := f.sub sdiff_subset (Subset.refl _)
  have rr := fr.sparse
  by_cases special : P.card = 3 ∧ R.card = 5 ∧ Pent G R
  · obtain ⟨p,r,h⟩ := special
    have := m.pent_rest f s t hα p r h
    have pp := trivial_cut G P
    rw [p] at pp
    rw [show A.card = 8 by omega]
    omega
  by_cases thin : 7 ≤ P.card ∧ Indep G P ∧ R.card ≤ 2
  · exact m.small_rest f s t hα closed root no thin.1 thin.2.1 thin.2.2 size
  obtain ⟨q,cq⟩ := cut_even G R
  have g := trivial_cut G R
  -- After halving the peeling inequality, the cost outside P and X is
  -- at most 2|R| + e(R) + 2|B ∖ X|. Here q counts the edges of R.
  have e := arithmetic A.card P.card R.card X.card (B \ X).card (2*R.card + q)
    (cut G P P) (cut G X P) nr lp lx ux (by omega) space (by omega)
    (by intro r; rw [r] at g; omega) (by intro r; rw [r] at g; omega)
    (by intro r; rw [r] at g; omega) (by
      intro p r
      have := fr.no_pent (fun h => special ⟨p,r,h⟩) (by omega)
      omega) (by
      intro r
      have u := fr.sharp (by omega) (by omega)
      rw [r] at u
      omega) (by
      rcases m.sides with ind|⟨l,w⟩
      · have cap : P.card ≤ 8 := by
          have le := hα P ind
          by_contra! big
          have eq : P = A := by
            apply eq_of_subset_of_card_le s
            by_contra! h
            obtain ⟨u,hu,out⟩ := other_vertex h
            obtain ⟨i,hi,ui⟩ := saturate hα ind (by omega) u out
            exact out (m.closure f.toFan s t hi hu ui.symm)
          apply no
          rw [eq,root] at le big ind
          exact ⟨by omega,ind⟩
        exact .inl ⟨cut_zero G ind,cut_le G fun _ _ => deg_le G _ _,cap,
          or_iff_not_imp_left.mpr fun h => Nat.le_of_not_gt fun r => thin ⟨by omega,ind,by omega⟩⟩
      right
      refine ⟨l,?_⟩
      by_cases small : P.card ≤ 3
      · left
        rw [mul_comm]
        exact cut_le G fun _ _ => (deg_le G _ _).trans small
      exact w.imp_right fun u => u.imp_right fun k => ⟨by omega,k⟩)
  omega

end OffDiagOdd.C7
