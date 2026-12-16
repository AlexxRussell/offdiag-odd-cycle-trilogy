import C5Counts

/-! For A = N(v), write S(v) for the sum of the degrees on A. We seek
L d(v) + S(v) ≤ d(v)² + M. Summation cancels the two second moments.

The first cut counts links back to A. At order 25, a violation of the
local inequality forces the rows with at least two links to intersect
pairwise. They then serve as centers for a second cut, giving a direct
bound on the total number of edges. -/

open SimpleGraph Finset

namespace OffDiagOdd
namespace C5

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C F U W J Z : Finset V} {k p : ℕ} {v : V}

lemma Cap.sizes (h : Cap G C p) (no : Free G) :
    (p = 0 → C.card = 0) ∧ (p = 1 → C.card ≤ 4) ∧ (p = 2 → C.card ≤ 8) := by
  refine ⟨?_,fun e => no.clique_size (e ▸ h : Cap G C 1).complete,fun e => no.two (e ▸ h)⟩
  rintro rfl
  by_contra hn
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have := h {x} (singleton_subset_iff.mpr hx) (by simp [Stable])
  simp at this

/-- Split U according to the number of neighbors in A. -/
structure Cut (G : SimpleGraph V) [DecidableRel G.Adj] (A U B F C : Finset V) : Prop where
  all : B ∪ (F ∪ C) = U
  left : Disjoint B (F ∪ C)
  right : Disjoint F C
  rich : ∀ x ∈ B, 2 ≤ deg G A x
  single : ∀ x ∈ F, deg G A x = 1
  none : ∀ x ∈ C, ∀ a ∈ A, ¬ G.Adj x a

lemma cut (G : SimpleGraph V) [DecidableRel G.Adj] (A U : Finset V) :
    ∃ B F C, Cut G A U B F C := by
  refine ⟨U.filter fun x => 2 ≤ deg G A x, U.filter fun x => deg G A x = 1,
    U.filter fun x => deg G A x = 0,?_,?_,?_,fun _ h => (mem_filter.mp h).2,
    fun _ h => (mem_filter.mp h).2,?_⟩
  · ext; simp only [mem_union,mem_filter]; grind
  · simp only [Finset.disjoint_left,mem_union,mem_filter]; grind
  · simp only [Finset.disjoint_left,mem_filter]; grind
  · intro x hx a ha e
    have := card_pos.mpr (show (row G A x).Nonempty from ⟨a,mem_row.mpr ⟨ha,e⟩⟩)
    exact (Nat.ne_of_gt this) (mem_filter.mp hx).2

lemma Cut.links (s : Cut G A U B F C) : mass G U A = mass G B A + F.card := by
  have h : mass G F A = F.card := by
    unfold mass
    rw [sum_congr rfl s.single]; simp
  rw [← s.all, mass_add G s.left, mass_add G s.right,h,mass_zero s.none,add_zero]

lemma Cut.sub (s : Cut G A U B F C) : B ⊆ U ∧ F ∪ C ⊆ U ∧ B ∪ F ⊆ U := by
  rw [← s.all]
  exact ⟨subset_union_left,subset_union_right,union_subset_union (Subset.refl _) subset_union_left⟩

lemma Cut.layer (s : Cut G A U B F C) (no : Free G) (dis : Disjoint U A)
    (join : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ∃ z, z ∉ U ∧ G.Adj a z ∧ G.Adj b z) : Layer G (B ∪ F) A := by
  refine ⟨dis.mono_left s.sub.2.2, ?_, ?_⟩
  · intro x hx
    have h : 0 < deg G A x := by
      rcases mem_union.mp hx with h|h
      · exact lt_of_lt_of_le (by decide) (s.rich x h)
      · rw [s.single x h]; decide
    obtain ⟨a,ha⟩ := card_pos.mp h
    exact ⟨a,mem_row.mp ha⟩
  · intro x hx y hy xy a ha xa b hb yb
    by_contra ne
    obtain ⟨z,hz,az,bz⟩ := join a ha b hb ne
    have xu := s.sub.2.2 hx
    have yu := s.sub.2.2 hy
    exact no.five xy yb bz az.symm xa.symm (apart dis xu hb) (fun e => hz (e ▸ xu))
      (fun e => hz (e ▸ yu)) (apart dis yu ha) (Ne.symm ne)

lemma Cut.isolated (s : Cut G A U B F C) (l : Layer G (B ∪ F) A) :
    ∀ x ∈ B, ∀ y ∈ B ∪ F, ¬ G.Adj x y := by
  intro x hx y hy xy
  obtain ⟨a,ha,ya⟩ := l.hit y hy
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (s.rich x hx) a
  exact ba (l.same x (mem_union_left _ hx) y hy xy b (mem_row.mp hb).1
    (mem_row.mp hb).2 a ha ya)

lemma Cut.budget (s : Cut G A U B F C) (no : Free G) (l : Layer G (B ∪ F) A)
    (cap : Cap G (B ∪ F) k) :
    3*B.card + F.card ≤ 3*k ∧ Cap G F (k-B.card) := by
  have h := s.isolated l
  have st : Stable G B := fun _ hx _ hy => h _ hx _ (mem_union_left _ hy)
  have small := cap.reduce (Subset.refl _) st (s.left.mono_right subset_union_left)
    (fun _ hx _ hy => h _ hx _ (mem_union_right _ hy))
  have nb := cap _ subset_union_left st
  obtain ⟨I,sub,i,le⟩ := (l.sub subset_union_right).ind no
  have := small _ sub i
  exact ⟨by omega,small⟩

lemma Cut.tail (s : Cut G A U B F C) (no : Free G) (l : Layer G (B ∪ F) A)
    (dis : Disjoint U A) (cap : Cap G U 8) (res : Cap G C p)
    (shared : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∃ z ∈ A, G.Adj a z ∧ G.Adj b z) :
    ∃ w j t, Tail B.card C.card F.card p (mass G U U) w j t := by
  have bu := s.sub.1
  have yu := s.sub.2.1
  have cu : C ⊆ U := subset_union_right.trans yu
  have iso := s.isolated l
  have st : Stable G B := fun _ hx _ hy => iso _ hx _ (mem_union_left _ hy)
  have bf := (s.budget no l (fun _ u => cap _ (u.trans s.sub.2.2))).2
  obtain ⟨W,J,Z,t⟩ := cut G B (F ∪ C)
  have ly := t.layer no s.left.symm (by
    intro a ha b hb ne
    obtain ⟨z,hz,az,bz⟩ := shared a ha b hb ne
    exact ⟨z,fun h => Finset.disjoint_left.mp dis (yu h) hz,az,bz⟩)
  have sub : W ∪ J ⊆ C := by
    intro x hx
    obtain ⟨b,hb,xb⟩ := ly.hit x hx
    exact (mem_union.mp (t.sub.2.2 hx)).resolve_left fun xf =>
      iso _ hb _ (mem_union_right _ xf) xb.symm
  have zs : Z ⊆ F ∪ C := subset_union_right.trans t.sub.2.1
  have zcap := cap.reduce (union_subset bu (zs.trans yu)) st (s.left.mono_right zs)
    (fun _ hb _ hz e => t.none _ hz _ hb e.symm)
  obtain ⟨z0,z1,z2⟩ := zcap.sizes no
  have n := (t.budget no ly (fun _ h => res _ (h.trans sub))).1
  have split := congrArg Finset.card t.all
  rw [card_union_of_disjoint t.left,card_union_of_disjoint t.right,
    card_union_of_disjoint s.right] at split
  have cost : mass G U U ≤ 2*(W.card*B.card+J.card) + mass G (F ∪ C) (F ∪ C) := by
    have link := t.links
    have mx : mass G W B ≤ W.card*B.card := mass_le fun _ _ => card_le_card (filter_subset _ _)
    rw [← s.all,mass_split G s.left,mass_zero st,mass_comm G B (F ∪ C)]
    omega
  refine ⟨W.card,J.card,Z.card,by omega,n,fun e => z0 (by omega),
    fun e => z1 (by omega),fun e => z2 (by omega),?_,?_⟩
  · have lF := l.sub (show F ⊆ B ∪ F from subset_union_right)
    have h := lF.edges no
    have ec := mass_bound G C
    have ef : mass G C F ≤ C.card * (4*(8-B.card)-F.card) := mass_le fun x hx =>
      lF.outside no bf x (fun u => Finset.disjoint_left.mp s.right u hx)
        (fun u => Finset.disjoint_left.mp dis (cu hx) u)
    rw [mass_split G s.right,mass_comm G F C] at cost
    omega
  · intro b z
    have cl := (show Cap G Z 1 by simpa [b] using zcap).complete
    have dz : Disjoint (W ∪ J) Z :=
      disjoint_union_left.mpr ⟨t.left.mono_right subset_union_right,t.right⟩
    have cross : mass G (W ∪ J) Z ≤ (W ∪ J).card * 1 := mass_le fun _ hx =>
      no.clique_row cl z.ge (Finset.disjoint_left.mp dz hx)
    have e := ly.edges no
    have size := card_union_of_disjoint (t.left.mono_right (show J ⊆ J ∪ Z from subset_union_left))
    have ez := mass_bound G Z
    rw [z] at ez
    rw [← t.all,← union_assoc,mass_split G dz] at cost
    omega


/-- Nonisolated neighbors can occur in a row of size at least two only
as an isolated edge of the neighborhood. -/
lemma row_type (no : Free G) (av : ∀ a ∈ A, G.Adj v a)
    {x : V} (xv : x ≠ v) (xa : x ∉ A) (rich : 2 ≤ deg G A x)
    {R Q : Finset V} (part : R ∪ Q = A)
    (hit : ∀ a ∈ Q, ∃ b ∈ Q, G.Adj a b) :
    row G A x ⊆ R ∨ deg G A x = 2 ∧ Q.card ≠ 0 ∧ Q.card ≠ 3 := by
  have qs : Q ⊆ A := part ▸ subset_union_right
  have pair (a) (ha : a ∈ row G A x) (b) (hb : b ∈ Q) (ab : G.Adj a b) :
      row G A x = {a,b} := by
    have sub : row G A x ⊆ {a,b} := by
      intro c hc
      obtain ⟨ca,xc⟩ := mem_row.mp hc
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact no.five (mem_row.mp ha).2 ab (av _ (qs hb)).symm (av _ ca) xc.symm
        (fun e => xa (e ▸ qs hb)) xv (av _ (mem_row.mp ha).1).ne.symm
        (Ne.symm h.1) (Ne.symm h.2)
    exact eq_of_subset_of_card_le sub (by rw [card_pair ab.ne]; exact rich)
  by_cases sub : row G A x ⊆ R
  · exact .inl sub
  obtain ⟨a,ha,ar⟩ := not_subset.mp sub
  have aq := (mem_union.mp (part.symm ▸ (mem_row.mp ha).1 : a ∈ R ∪ Q)).resolve_left ar
  obtain ⟨b,hb,ab⟩ := hit _ aq
  have eq := pair a ha b hb ab
  have inc : row G A x ⊆ Q := eq ▸ insert_subset aq (singleton_subset_iff.mpr hb)
  have size : deg G A x = 2 := by rw [deg,eq,card_pair ab.ne]
  refine .inr ⟨size, Nat.ne_of_gt (card_pos.mpr ⟨a,aq⟩),?_⟩
  intro q3
  have left := card_sdiff_add_card_eq_card inc
  change (Q \ row G A x).card + deg G A x = _ at left
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (Q \ row G A x).card by omega)
  obtain ⟨d,hd,cd⟩ := hit c (mem_sdiff.mp hc).1
  have dr : d ∈ row G A x := by
    by_contra hn
    exact cd.ne (card_le_one.mp (show (Q \ row G A x).card ≤ 1 by omega) _ hc _
      (mem_sdiff.mpr ⟨hd,hn⟩))
  apply (mem_sdiff.mp hc).2
  rw [pair _ dr _ (mem_sdiff.mp hc).1 cd.symm]
  simp

lemma overlap_rows {R Q : Finset V} (part : R.card + Q.card = A.card)
    (rr : 2 ≤ R.card) (rows : ∀ x ∈ B, row G A x ⊆ R ∨
      deg G A x = 2 ∧ Q.card ≠ 0 ∧ Q.card ≠ 3)
    (ok : ¬ Loss A.card R.card B.card (mass G B A)) :
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∃ z ∈ A, G.Adj a z ∧ G.Adj b z := by
  intro a ha b hb ne
  by_contra bad
  have ds : Disjoint (row G A a) (row G A b) := Finset.disjoint_left.mpr fun z za zb =>
    bad ⟨z,(mem_row.mp za).1,(mem_row.mp za).2,(mem_row.mp zb).2⟩
  have upper (x) (hx : x ∈ B) : deg G A x ≤ R.card :=
    (rows x hx).elim card_le_card (fun h => h.1.symm ▸ rr)
  let D := ({a,b} : Finset V)
  have sub : D ⊆ B := insert_subset ha (singleton_subset_iff.mpr hb)
  have rest : mass G (B \ D) A ≤ (B \ D).card * R.card :=
    mass_le fun x h => upper x (mem_sdiff.mp h).1
  have hn := card_sdiff_add_card_eq_card sub
  rw [show D.card = 2 from card_pair ne] at hn
  have total : mass G (B \ D) A + mass G D A = mass G B A := sum_sdiff sub
  rw [show mass G D A = deg G A a + deg G A b by simp [mass,D,ne]] at total
  have e := congrArg (· * R.card) hn
  rw [Nat.add_mul] at e
  apply ok
  have aa := upper a ha
  have bb := upper b hb
  rcases rows a ha with ax|⟨ax,_,_⟩ <;> rcases rows b hb with bx|⟨bx,_,_⟩
  · have h := card_le_card (union_subset ax bx)
    rw [card_union_of_disjoint ds] at h
    unfold deg at *
    constructor <;> omega
  all_goals constructor <;> omega

variable [Fintype V]

omit [DecidableEq V] in
lemma row_univ (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    row G univ x = G.neighborFinset x := by ext; simp

omit [DecidableEq V] in
lemma handshaking (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G univ univ = 2 * G.edgeFinset.card := by
  simpa only [mass, deg, row_univ,card_neighborFinset_eq_degree] using
    G.sum_degrees_eq_twice_card_edges

/-- Count all degrees in the first layer, then count all edges of G. -/
lemma account (av : ∀ a ∈ A, G.Adj v a) (va : v ∉ A) (vu : v ∉ U)
    (whole : {v} ∪ (A ∪ U) = univ) (au : Disjoint A U) (s : Cut G A U B F C)
    (out : ∀ u ∈ U, ¬ G.Adj v u) :
    mass G A univ = A.card + mass G A A + mass G B A + F.card ∧
    2*G.edgeFinset.card = 2*A.card + mass G A A + 2*mass G B A + 2*F.card + mass G U U := by
  have vd : Disjoint {v} (A ∪ U) := by simp [va,vu]
  have link : mass G {v} A = A.card := by
    rw [mass,sum_singleton,deg,row,filter_true_of_mem av]
  have al : mass G A univ = A.card + mass G A A + mass G B A + F.card := by
    rw [mass_comm,← whole,mass_add G vd,mass_add G au,link,s.links]
    omega
  refine ⟨al,?_⟩
  have e := mass_split G vd
  have self : mass G {v} {v} = 0 := by simp [mass,deg,row]
  have vU : mass G {v} U = 0 := mass_zero (by simpa using out)
  rw [whole,handshaking,self,mass_split G au,mass_comm G {v},mass_add G au,
    mass_comm G A {v},mass_comm G U {v},vU,link,mass_comm G A U,s.links] at e
  omega

/-- The isolated part R can be taken in full alongside a stable subset of
the remaining neighbors Q. This also bounds independence in C. -/
lemma inspect (no : Free G) (cap : Cap G univ k) (hk : 1 ≤ k) (v : V) :
    ∃ r i b f c p x, Counts (Fintype.card V) k (G.degree v) r i b f c p x ∧
      mass G (row G univ v) univ = G.degree v+i+x+f ∧
      (Fintype.card V = 25 → k = 9 → High (G.degree v) i x f → G.edgeFinset.card ≤ 91) := by
  let A := row G univ v
  let U := univ \ insert v A
  have av (a) (h : a ∈ A) := (mem_row.mp h).2
  have va : v ∉ A := by simp [A]
  have vu : v ∉ U := by simp [U]
  have au : Disjoint A U := Finset.disjoint_left.mpr fun a ha hu =>
    (mem_sdiff.mp hu).2 (mem_insert_of_mem ha)
  have out (u) (hu : u ∈ U) (e : G.Adj v u) :=
    (mem_sdiff.mp hu).2 (mem_insert_of_mem (mem_row.mpr ⟨mem_univ _,e⟩))
  have whole : {v} ∪ (A ∪ U) = univ := by ext; simp [U]; tauto
  have size : G.degree v = A.card := by rw [show A = G.neighborFinset v from row_univ G v,
    card_neighborFinset_eq_degree]
  rw [size]
  have capU : Cap G U (k-1) := by
    simpa only [card_singleton] using cap.reduce (I := {v}) (T := U) (subset_univ _)
      (by simp [Stable]) (by simp [vu]) (by simpa using out)
  obtain ⟨B,F,C,s⟩ := cut G A U
  have l := s.layer no au.symm (fun _ ha _ hb _ => ⟨v,vu,(av _ ha).symm,(av _ hb).symm⟩)
  have bf := (s.budget no l (fun _ sub => capU _ (sub.trans s.sub.2.2))).1
  let R := A.filter fun a => deg G A a = 0
  let Q := A \ R
  have ra : R ⊆ A := filter_subset _ _
  have qa : Q ⊆ A := sdiff_subset
  have part : R ∪ Q = A := union_sdiff_of_subset ra
  have rq : Disjoint R Q := disjoint_sdiff_self_right
  have zero (x) (hx : x ∈ R) (y) (hy : y ∈ A) (e : G.Adj x y) : False :=
    (Nat.ne_of_gt (card_pos.mpr (show (row G A x).Nonempty from ⟨y,mem_row.mpr ⟨hy,e⟩⟩)))
      (mem_filter.mp hx).2
  have hit (a) (ha : a ∈ Q) : ∃ b ∈ Q, G.Adj a b := by
    have n : deg G A a ≠ 0 := fun e => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨qa ha,e⟩)
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨ba,ab⟩ := mem_row.mp hb
    exact ⟨b,mem_sdiff.mpr ⟨ba,fun br => zero b br a (qa ha) ab.symm⟩,ab⟩
  have n : R.card + Q.card = A.card := by rw [← card_union_of_disjoint rq,part]
  have mq : mass G A A = mass G Q Q := by
    have h := mass_split G rq
    rw [part,mass_zero (fun _ hx _ hy => zero _ hx _ (ra hy)),
      mass_zero (fun _ hx _ hy => zero _ hx _ (qa hy))] at h
    omega
  have ql := layer_at (a := v) (S := Q) G fun _ ha => av _ (qa ha)
  obtain ⟨I,iq,ind,le⟩ := ql.ind no
  have st : Stable G (R ∪ I) := by
    intro a ha b hb ab
    have sub : R ∪ I ⊆ A := union_subset ra (iq.trans qa)
    rcases mem_union.mp ha with h|h
    · exact zero _ h _ (sub hb) ab
    rcases mem_union.mp hb with g|g
    · exact zero _ g _ (sub ha) ab.symm
    exact ind _ h _ g ab
  have small := cap _ (subset_univ _) st
  have ri : R ∪ I ⊆ A := union_subset ra (iq.trans qa)
  have cu : C ⊆ U := subset_union_right.trans s.sub.2.1
  have res := cap.reduce (T := C) (subset_univ _) st (au.mono ri cu)
    (fun _ h _ j e => s.none _ j _ (ri h) e.symm)
  rw [card_union_of_disjoint (rq.mono_right iq)] at small res
  obtain ⟨z,o,t⟩ := res.sizes no
  have rows (x) (hx : x ∈ B) := row_type no av
    (show x ≠ v from fun e => vu (e ▸ s.sub.1 hx))
    (fun xa => Finset.disjoint_left.mp au xa (s.sub.1 hx)) (s.rich x hx) part hit
  obtain ⟨al,tot⟩ := account av va vu whole au s out
  have cnt : Counts (Fintype.card V) k A.card R.card (mass G A A) B.card F.card C.card
      (k-(R.card+I.card)) (mass G B A) := by
    refine ⟨?_,by omega,?_,?_,?_,by omega,by omega,z,o,t⟩
    · have nc := congrArg Finset.card whole
      rw [card_union_of_disjoint (by simp [va,vu]),card_singleton,
        card_union_of_disjoint au,← s.all,card_union_of_disjoint s.left,
        card_union_of_disjoint s.right,card_univ] at nc
      omega
    · have := ql.edges no
      omega
    · intro h
      have eq : A.card - R.card = Q.card := by omega
      rw [mq,eq]
      have hq := Nat.mul_le_mul_left Q.card (show Q.card-1 ≤ 1 by omega)
      rw [mul_one] at hq
      exact (mass_bound G Q).trans hq
    · apply mass_le
      intro x hx
      rcases rows x hx with u|⟨e,_,_⟩
      · exact (card_le_card u).trans (le_max_right _ _)
      · rw [e]; exact le_max_left _ _
  refine ⟨_,_,_,_,_,_,_,cnt,al,?_⟩
  intro nv ke hi
  rw [nv,ke] at cnt
  have rr : 2 ≤ R.card := le_trans (by decide : 2 ≤ 6) (start25 cnt hi).1
  have sh := overlap_rows n rr rows (cnt.overlap hi)
  rw [ke] at capU res
  obtain ⟨w,j,t',tail⟩ := s.tail no l au.symm capU res sh
  have := cnt.order25 hi tail
  omega

omit [DecidableEq V] in
/-- Summing the neighbor-degree sums gives the second moment exactly. -/
lemma second_moment (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, mass G (row G univ v) univ = ∑ v, G.degree v * G.degree v := by
  have eq (v : V) : mass G (row G univ v) univ =
      ∑ u, if G.Adj v u then G.degree u else 0 := by
    rw [← sum_filter]
    unfold mass
    exact sum_congr rfl fun u _ => by rw [deg,row_univ,card_neighborFinset_eq_degree]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have rev : (univ.filter fun v => G.Adj v u) = G.neighborFinset u := by
    ext v
    simp [G.adj_comm v u]
  rw [← sum_filter,sum_const,smul_eq_mul,rev,card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma average {L M : ℕ} (h : ∀ v, L*G.degree v + mass G (row G univ v) univ ≤
    G.degree v * G.degree v + M) :
    L * (2*G.edgeFinset.card) ≤ Fintype.card V * M := by
  have e := sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,second_moment,sum_const,card_univ,
    smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at e
  omega

/-- At 25 vertices the local method needs L = 14 and M = 103.
If it fails even at one vertex, the second cut gives the bound directly. -/
lemma order25 (n : Fintype.card V = 25) (hno : Free G) (cap : Cap G univ 9) :
    G.edgeFinset.card ≤ 91 := by
  by_contra! big
  have h := average (G := G) (L := 14) (M := 103) (by
    intro v
    obtain ⟨r,i,b,f,c,p,x,_,eq,dense⟩ := inspect hno cap (by decide) v
    have low : ¬ High (G.degree v) i x f :=
      fun high => big.not_ge (dense n rfl high)
    unfold High at low
    omega)
  rw [n] at h
  omega

end C5
open C5

/-- For a ≥ 5 the numerator simplifies to (8a+1)·9a·(a-1).
The correction at a = 4 gives an edge bound of 172. -/
theorem c5_free_edge_general (a : ℕ) (ha : 4 ≤ a)
    (G : SimpleGraph (Fin (8*a+1))) [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin (8*a+1)), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 3*a) :
    G.edgeFinset.card ≤ (8*a+1) * (9*a*(a-1) + 2*(5-a)) / (6*a-3) := by
  have cap : Cap G univ (3*a) := fun I _ => halpha I
  have h := average (G := G) (L := 6*a-3) (M := 18*a*(a-1) + 4*(5-a)) (by
    intro v
    obtain ⟨r,i,b,f,c,p,x,cnt,eq,_⟩ := inspect hno cap (by omega) v
    rw [Fintype.card_fin] at cnt
    rw [eq]
    exact cnt.general ha)
  rw [Fintype.card_fin] at h
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 6*a-3)).mpr
  linarith only [h]

theorem c5_free_edge_le_91_of_25_9
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 9) :
    G.edgeFinset.card ≤ 91 :=
  C5.order25 (Fintype.card_fin _) hno (fun I _ => halpha I)

theorem c5_free_edge_le_177_of_33_12
    (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin 33), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 12) :
    G.edgeFinset.card ≤ 177 :=
  (c5_free_edge_general 4 (by decide) G hno halpha).trans (by decide)

theorem c5_free_edge_le_273_of_41_15
    (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 5 ⊑ G))
    (halpha : ∀ I : Finset (Fin 41), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 15) :
    G.edgeFinset.card ≤ 273 :=
  c5_free_edge_general 5 (by decide) G hno halpha

#print axioms c5_free_edge_general
#print axioms c5_free_edge_le_91_of_25_9
#print axioms c5_free_edge_le_177_of_33_12
#print axioms c5_free_edge_le_273_of_41_15

end OffDiagOdd
