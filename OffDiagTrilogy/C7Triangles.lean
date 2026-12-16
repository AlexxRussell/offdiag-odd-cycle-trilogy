module

public import OffDiagTrilogy.C7Counts

@[expose] public section

namespace OffDiagOdd.C7
open SimpleGraph Finset

/-- Neighbors joined by an edge belonging to no triangle. -/
noncomputable def plain (G : Graph) [DecidableRel G.Adj] (v : V) : VS :=
  (N G v).filter fun x => ∀ y ∈ N G v, ¬ G.Adj x y

variable {G : Graph} [DecidableRel G.Adj] {v x y z a b c : V}

lemma plain_mem : x ∈ plain G v ↔ G.Adj v x ∧ ∀ y ∈ N G v, ¬ G.Adj x y := by
  rw [plain,mem_filter,inN]

lemma plain_ind (v : V) : Indep G (plain G v) :=
  fun _ hx _ hy => (plain_mem.mp hx).2 _ (inN.mpr (plain_mem.mp hy).1)

lemma separate (e : G.Adj x y) (h : a ∈ plain G x) : ¬ G.Adj y a :=
  fun f => (plain_mem.mp h).2 _ (inN.mpr e) f.symm

lemma plain_dis (e : G.Adj x y) : Disjoint (plain G x) (plain G y) :=
  disjoint_left.mpr fun _ h k => separate e h (plain_mem.mp k).1

lemma plain_small (hα : Alpha G) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    (plain G x).card ≤ 8 := by
  have no : y ∉ plain G x := fun h => separate xz h yz.symm
  have t := hα (insert y (plain G x)) (by
    intro u hu w hw
    simp only [mem_insert] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · simp
    · exact separate xy hw
    · exact fun e => separate xy hu e.symm
    · exact plain_ind _ _ hu _ hw)
  rw [card_insert_of_notMem no] at t
  omega

lemma cross_exists {A B : VS} (hα : Alpha G) (ia : Indep G A) (ib : Indep G B)
    (d : Disjoint A B) (h : 9 < A.card + B.card) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  by_contra! no
  have t := hα (A ∪ B) (by
    intro u hu w hw
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hw with hw | hw
    · exact ia _ hu _ hw
    · exact no _ hu _ hw
    · exact fun e => no _ hw _ hu e.symm
    · exact ib _ hu _ hw)
  rw [card_union_of_disjoint d] at t
  omega

lemma two_links (hn : ¬ cycleGraph 7 ⊑ G) (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) {d : V} (ha : a ∈ plain G x) (hb : b ∈ plain G y)
    (hc : c ∈ plain G x) (hd : d ∈ plain G z) (ac : a ≠ c)
    (ab : G.Adj a b) (cd : G.Adj c d) : False := by
  have xa := (plain_mem.mp ha).1
  have yb := (plain_mem.mp hb).1
  have xc := (plain_mem.mp hc).1
  have zd := (plain_mem.mp hd).1
  have xb := separate xy.symm hb
  have xd := separate xz.symm hd
  have ya := separate xy ha
  have yc := separate xy hc
  have yd := separate yz.symm hd
  have za := separate xz ha
  have zb := separate yz hb
  have zc := separate xz hc
  apply hn
  refine cycle7 G ?_ xa ab yb.symm yz zd cd.symm xc.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  have nz := xy.ne
  have nx := xz.ne
  have ny := yz.ne
  have n1 := xa.ne
  have n2 := yb.ne
  have n3 := xc.ne
  have n4 := zd.ne
  have n5 := ab.ne
  have n6 := cd.ne
  have zx := xz.symm
  have yx := xy.symm
  have zy := yz.symm
  repeat
    first | apply And.intro | grind

lemma attachment_pair_bound (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G)
    {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
      (l : 10 ≤ (plain G i).card + (plain G j).card) :
      (plain G i).card + (plain G k).card ≤ 10 := by
    obtain ⟨u,hu,w,hw,uw⟩ :=
      cross_exists hα (plain_ind _) (plain_ind _) (plain_dis ij) l
    by_contra! big
    have sub : (plain G i).erase u ⊆ plain G i := erase_subset _ _
    obtain ⟨p,hp,q,hq,pq⟩ := cross_exists hα
      (fun _ h _ h' => plain_ind i _ (sub h) _ (sub h')) (plain_ind _)
      ((plain_dis ik).mono_left sub) (by rw [card_erase_of_mem hu]; omega)
    exact two_links hn ij ik jk hu hw (sub hp) hq (mem_erase.mp hp).1.symm uw pq

/-- For a fixed triangle, the three sets of neighbors reached by edges
outside all triangles have at most seventeen members in total. -/
lemma plain_sum (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    (plain G x).card + (plain G y).card + (plain G z).card ≤ 17 := by
  have lx := plain_small hα xy xz yz
  have ly := plain_small hα xy.symm yz xz
  have lz := plain_small hα xz.symm yz.symm xy
  have := attachment_pair_bound hn hα xy xz yz
  have := attachment_pair_bound hn hα xy.symm yz xz
  have := attachment_pair_bound hn hα xz.symm yz.symm xy
  have := attachment_pair_bound hn hα xz xy yz.symm
  have := attachment_pair_bound hn hα yz xy.symm xz.symm
  have := attachment_pair_bound hn hα yz.symm xz.symm xy.symm
  omega

lemma four_plain (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G)
    (xy : G.Adj x y) (xz : G.Adj x z) (xv : G.Adj x v)
    (yz : G.Adj y z) (yv : G.Adj y v) (zv : G.Adj z v) :
    (plain G x).card + (plain G y).card + (plain G z).card + (plain G v).card ≤ 20 := by
  have := attachment_pair_bound hn hα xy xz yz
  have := attachment_pair_bound hn hα xy.symm yv xv
  have := attachment_pair_bound hn hα zv xz.symm xv.symm
  have := attachment_pair_bound hn hα zv.symm yv.symm yz.symm
  omega

/-- A clique with no triangle continuing beyond its boundary. -/
structure Block (G : Graph) [DecidableRel G.Adj] (C : VS) : Prop where
  size : 3 ≤ C.card
  clique : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j
  closed : ∀ i ∈ C, ∀ j ∈ N G i, j ∉ C → j ∈ plain G i

variable {C : VS}

lemma other_vertex {A : VS} (h : A.card < C.card) : ∃ a ∈ C, a ∉ A :=
  exists_mem_notMem_of_card_lt_card h

lemma outside_ind (hn : ¬ cycleGraph 7 ⊑ G) (h : Block G C) (big : 5 ≤ C.card) :
    Indep G ((univ \ C).filter fun u => ∃ i ∈ C, G.Adj i u) := by
  intro a ha b hb ab
  obtain ⟨ha,x,hx,xa⟩ := mem_filter.mp ha
  obtain ⟨hb,y,hy,yb⟩ := mem_filter.mp hb
  have ac := (mem_sdiff.mp ha).2
  have bc := (mem_sdiff.mp hb).2
  have xy : x ≠ y := by
    rintro rfl
    exact (plain_mem.mp (h.closed _ hx _ (inN.mpr xa) ac)).2 _ (inN.mpr yb) ab
  obtain ⟨p,hp,po⟩ := other_vertex (show ({x,y} : VS).card < C.card by
    rw [card_pair xy]; omega)
  simp only [mem_insert,mem_singleton,not_or] at po
  have px : p ≠ x := po.1
  have py : p ≠ y := po.2
  obtain ⟨q,hq,qo⟩ := other_vertex (show ({p,x,y} : VS).card < C.card by
    rw [card_insert_of_notMem (by simp [px,py]),card_pair xy]; omega)
  simp only [mem_insert,mem_singleton,not_or] at qo
  have qp : q ≠ p := qo.1
  have qx : q ≠ x := qo.2.1
  have qy : q ≠ y := qo.2.2
  obtain ⟨r,hr,ro⟩ := other_vertex (show ({q,p,x,y} : VS).card < C.card by
    rw [card_insert_of_notMem (by simp [qp,qx,qy]),card_insert_of_notMem (by simp [px,py]),
      card_pair xy]; omega)
  simp only [mem_insert,mem_singleton,not_or] at ro
  have rq : r ≠ q := ro.1
  have rx : r ≠ x := ro.2.2.1
  have ne := ab.ne
  apply hn
  refine cycle7 G ?_ xa ab yb.symm (h.clique _ hy _ hp py.symm)
    (h.clique _ hp _ hq qp.symm) (h.clique _ hq _ hr rq.symm) (h.clique _ hr _ hx rx)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  repeat
    first | apply And.intro | grind

lemma outer_bound (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G) (h : Block G C)
    (big : 5 ≤ C.card) : cut G (univ \ C) C ≤ 9 := by
  have cap := hα _ (outside_ind hn h big)
  have le (u) (hu : u ∈ univ \ C) :
      deg G C u ≤ if ∃ i ∈ C, G.Adj i u then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi,ui⟩ := (mem_nb G).mp hi
      obtain ⟨hj,uj⟩ := (mem_nb G).mp hj
      by_contra ne
      have p := h.closed _ hi _ (inN.mpr ui.symm) (mem_sdiff.mp hu).2
      exact (plain_mem.mp p).2 _ (inN.mpr (h.clique _ hi _ hj ne)) uj
    · rename_i no
      push Not at no
      exact le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr
        (fun x hx e => no x hx e.symm)))
  have t := sum_le_sum le
  rw [← sum_filter,sum_const, smul_eq_mul, mul_one] at t
  exact t.trans cap

lemma block_sum (hn : ¬ cycleGraph 7 ⊑ G) (hα : Alpha G) (h : Block G C) :
    cut G C univ ≤ 8 * C.card := by
  have sub : C ⊆ univ := subset_univ _
  have ub (u) (hu : u ∈ C) : deg G C u ≤ C.card - 1 := by
    have s : nb G C u ⊆ C.erase u := fun _ hv =>
      mem_erase.mpr ⟨((mem_nb G).mp hv).2.ne.symm,((mem_nb G).mp hv).1⟩
    exact (card_le_card s).trans (card_erase_of_mem hu).le
  have inner := cut_le G ub
  have sp := cut_add_right G (disjoint_sdiff : Disjoint C (univ \ C)) C
  rw [union_sdiff_of_subset sub] at sp
  have sz := h.size
  have lim := size_limit hn h.clique
  by_cases large : 5 ≤ C.card
  · have t := outer_bound hn hα h large
    rw [cut_comm G (univ \ C)] at t
    have num : C.card * (C.card - 1) + 9 ≤ 8 * C.card := by
      rcases (show C.card = 5 ∨ C.card = 6 by omega) with e|e <;> rw [e] <;> decide
    omega
  have le : cut G C (univ \ C) ≤ ∑ u ∈ C, (plain G u).card := by
    refine sum_le_sum fun u hu => card_le_card ?_
    intro x hx
    obtain ⟨hx,e⟩ := (mem_nb G).mp hx
    exact h.closed _ hu _ (inN.mpr e) (mem_sdiff.mp hx).2
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq sz
  obtain ⟨i,j,k,ij,ik,jk,e⟩ := card_eq_three.mp ca
  subst A
  have iC : i ∈ C := sa (by simp)
  have jC : j ∈ C := sa (by simp)
  have kC : k ∈ C := sa (by simp)
  have e1 := h.clique _ iC _ jC ij
  have e2 := h.clique _ iC _ kC ik
  have e3 := h.clique _ jC _ kC jk
  by_cases t : C.card = 3
  · have ce := eq_of_subset_of_card_le sa (by rw [t,ca])
    have p := plain_sum hn hα e1 e2 e3
    have u : (∑ a ∈ C, (plain G a).card) ≤ 17 := by
      rw [← ce]
      simpa [ij,ik,jk,add_assoc] using p
    rw [t] at inner
    omega
  have t4 : C.card = 4 := by omega
  obtain ⟨l,lC,lo⟩ := other_vertex (show ({i,j,k} : VS).card < C.card by omega)
  have sub4 := insert_subset lC sa
  have ce := eq_of_subset_of_card_le sub4 (by rw [card_insert_of_notMem lo,ca,t4])
  simp only [mem_insert,mem_singleton,not_or] at lo
  have p := four_plain hn hα (h.clique _ lC _ iC lo.1)
    (h.clique _ lC _ jC lo.2.1) (h.clique _ lC _ kC lo.2.2) e1 e2 e3
  have u : (∑ a ∈ C, (plain G a).card) ≤ 20 := by
    rw [← ce]
    simpa [ij,ik,jk,lo.1,lo.2.1,lo.2.2,add_assoc] using p
  rw [t4] at inner
  omega

end OffDiagOdd.C7
