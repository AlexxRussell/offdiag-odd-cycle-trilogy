module

public import OffDiagTrilogy.OffDiagDefs

@[expose] public section

/-! A layer consists of vertices with neighbors among a set of centers.
When adjacent vertices must use the same center, a path on four distinct
vertices would close to a five-cycle. This yields both the edge bound and
the independent sets used in the two counting arguments. -/

open SimpleGraph Finset

namespace OffDiagOdd.C5
variable {V : Type} {G : SimpleGraph V} {a b c d e : V}

abbrev Free (G : SimpleGraph V) := ¬ cycleGraph 5 ⊑ G

lemma Free.five (no : Free G) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (be : b ≠ e) (ce : c ≠ e) : False := by
  let f : Fin 5 → V := ![a,b,c,d,e]
  apply no
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact ab | exact bc | exact cd | exact de | exact ea
      | exact ab.symm | exact bc.symm | exact cd.symm | exact de.symm | exact ea.symm
  · intro i j h
    change f i = f j at h
    have := ab.ne
    have := bc.ne
    have := cd.ne
    have := de.ne
    have := ea.ne
    fin_cases i <;> fin_cases j <;> first | rfl | simp [f] at h; grind

variable {S T U I : Finset V} {k : ℕ}

def Stable (G : SimpleGraph V) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
def Cap (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ I : Finset V, I ⊆ S → Stable G I → I.card ≤ k
def Complete (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

lemma apart (h : Disjoint S T) (hx : a ∈ S) (hy : b ∈ T) : a ≠ b :=
  fun e => disjoint_left.mp h (e ▸ hx) hy

variable [DecidableEq V]

lemma Stable.add (hi : Stable G I) (h : ∀ y ∈ I, ¬ G.Adj a y) : Stable G (insert a I) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|hx₁ <;> rcases mem_insert.mp hy with rfl|hy₁
  · exact e.ne rfl
  · exact h _ hy₁ e
  · exact h _ hx₁ e.symm
  · exact hi _ hx₁ _ hy₁ e

lemma Cap.reduce (hc : Cap G S k) (sub : I ∪ T ⊆ S) (hi : Stable G I)
    (dis : Disjoint I T) (hn : ∀ x ∈ I, ∀ y ∈ T, ¬ G.Adj x y) :
    Cap G T (k - I.card) := by
  intro J hj hJ
  have h := hc (I ∪ J) ((union_subset_union (Subset.refl I) hj).trans sub) (by
    intro x hx y hy e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hi _ hx _ hy e
    · exact hn _ hx _ (hj hy) e
    · exact hn _ hy _ (hj hx) e.symm
    · exact hJ _ hx _ hy e)
  rw [card_union_of_disjoint (dis.mono_right hj)] at h
  omega

lemma Cap.complete (hc : Cap G S 1) : Complete G S := by
  intro x hx y hy ne
  by_contra hn
  have h := hc {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))
    (Stable.add (by simp [Stable]) (by simpa using hn))
  simp [ne] at h

omit [DecidableEq V]
variable [DecidableRel G.Adj]

def row (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) := T.filter (G.Adj x)
abbrev deg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) := (row G T x).card
/-- Ordered adjacent pairs, counted twice on the diagonal S = T. -/
def mass (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) := ∑ x ∈ S, deg G T x

@[simp] lemma mem_row : b ∈ row G S a ↔ b ∈ S ∧ G.Adj a b := mem_filter

lemma mass_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    mass G S T = mass G T S := by
  have eq (X : Finset V) (x : V) : deg G X x = ∑ y ∈ X, if G.Adj x y then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]; rfl
  simp only [mass, eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [adj_comm (u := y)]

lemma mass_le (h : ∀ x ∈ S, deg G T x ≤ k) : mass G S T ≤ S.card * k :=
  sum_le_card_nsmul _ _ _ h

variable [DecidableEq V]

lemma mass_add (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint S T) (U : Finset V) :
    mass G (S ∪ T) U = mass G S U + mass G T U := sum_union h

lemma mass_split (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint S T) :
    mass G (S ∪ T) (S ∪ T) = mass G S S + 2 * mass G S T + mass G T T := by
  rw [mass_add G h, mass_comm G S, mass_comm G T, mass_add G h, mass_add G h, mass_comm G T S]
  omega

lemma mass_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    mass G S S ≤ S.card * (S.card - 1) := by
  apply mass_le
  intro x hx
  rw [← card_erase_of_mem hx]
  exact card_le_card fun y hy => mem_erase.mpr ⟨(mem_row.mp hy).2.ne.symm,(mem_row.mp hy).1⟩

omit [DecidableEq V] in
lemma mass_zero (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : mass G S T = 0 :=
  sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    h x hx y (mem_row.mp hy).1 (mem_row.mp hy).2)

/-- A vertex outside a four-clique has at most one neighbor in it. -/
lemma Free.clique_row (no : Free G) (cl : Complete G S) (n : 4 ≤ S.card) (ha : a ∉ S) :
    deg G S a ≤ 1 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp h
  obtain ⟨xs,ax⟩ := mem_row.mp hx
  obtain ⟨ys,ay⟩ := mem_row.mp hy
  have u := le_card_sdiff ({x,y} : Finset V) S
  rw [card_pair xy] at u
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp (show 1 < (S \ {x,y}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz hw
  exact no.five ax (cl x xs z hz.1 (Ne.symm hz.2.1)) (cl z hz.1 w hw.1 zw)
    (cl w hw.1 y ys hw.2.2) ay.symm (fun e => ha (e ▸ hz.1))
    (fun e => ha (e ▸ hw.1)) (Ne.symm hw.2.1) xy hz.2.2

lemma Free.clique_size (no : Free G) (cl : Complete G S) : S.card ≤ 4 := by
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have n := card_erase_of_mem hx
  have le := no.clique_row (S := S.erase x)
    (fun y hy z hz => cl y (mem_of_mem_erase hy) z (mem_of_mem_erase hz))
    (by omega) (notMem_erase _ _)
  have sub : S.erase x ⊆ row G (S.erase x) x := fun y hy =>
    mem_row.mpr ⟨hy,cl x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
  exact (by omega : ¬ (S.erase x).card ≤ 1) ((card_le_card sub).trans le)

/-- Every edge within the layer uses just one common center. -/
structure Layer (G : SimpleGraph V) (S T : Finset V) : Prop where
  dis : Disjoint S T
  hit : ∀ x ∈ S, ∃ u ∈ T, G.Adj x u
  same : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
    ∀ u ∈ T, G.Adj x u → ∀ v ∈ T, G.Adj y v → u = v

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma Layer.sub (l : Layer G S T) (s : U ⊆ S) : Layer G U T :=
  ⟨l.dis.mono_left s, fun x h => l.hit x (s h), fun x hx y hy => l.same x (s hx) y (s hy)⟩

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma Layer.follow (l : Layer G S T) (ha : a ∈ S) (hb : b ∈ S) (ab : G.Adj a b)
    (hc : c ∈ T) (ac : G.Adj a c) : G.Adj b c := by
  obtain ⟨v,hv,bv⟩ := l.hit b hb
  rwa [l.same a ha b hb ab c hc ac v hv bv]

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma Layer.path (l : Layer G S T) (no : Free G) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) : a = d := by
  obtain ⟨v,hv,av⟩ := l.hit a ha
  have dv := l.follow hc hd cd hv (l.follow hb hc bc hv (l.follow ha hb ab hv av))
  exact by_contra fun ad => no.five ab bc cd dv av.symm ac ad bd
    (apart l.dis hb hv) (apart l.dis hc hv)

omit [DecidableEq V] in
lemma Layer.dense (l : Layer G S T) (no : Free G) (h : ∀ x ∈ S, 1 < deg G S x)
    (ha : a ∈ S) : ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ d ∈ S, G.Adj a d → d = b ∨ d = c := by
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (h _ ha)
  obtain ⟨bs,ab⟩ := mem_row.mp hb
  obtain ⟨cs,ac⟩ := mem_row.mp hc
  obtain ⟨d,hd,da⟩ := exists_mem_ne (h b bs) a
  obtain ⟨ds,bd⟩ := mem_row.mp hd
  have dc := l.path no ds bs ha cs bd.symm ab.symm ac da bc
  subst d
  refine ⟨b,bs,c,cs,ab,ac,bd,fun z hz az => or_iff_not_imp_left.mpr fun zb => ?_⟩
  exact l.path no hz ha bs cs az.symm ab bd zb ac.ne

lemma Layer.edges (l : Layer G S T) (no : Free G) : mass G S S ≤ 2 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : ∃ x ∈ S, deg G S x ≤ 1
    · obtain ⟨x,hx,h⟩ := small
      have le := ih (S.erase x) (erase_ssubset hx) (l.sub (erase_subset _ _))
      have pos := card_pos.mpr ⟨x,hx⟩
      have cnt := card_erase_of_mem hx
      have sp := mass_split G (show Disjoint {x} (S.erase x) by simp)
      rw [singleton_union,insert_erase hx] at sp
      have u : mass G {x} (S.erase x) ≤ deg G S x := by
        rw [mass,sum_singleton]
        exact card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := mass_bound G {x}
      simp only [card_singleton] at this
      omega
    · push Not at small
      rw [mul_comm]
      apply mass_le
      intro a ha
      obtain ⟨b,_,c,_,_,_,bc,t⟩ := l.dense no small ha
      rw [← card_pair bc.ne]
      exact card_le_card fun d hd => by
        obtain ⟨ds,ad⟩ := mem_row.mp hd
        simpa only [mem_insert,mem_singleton] using t d ds ad

/-- Greedily remove a closed neighborhood of size at most two, or a triangle.
A distinguished subset meeting each triangle at most once gets the second bound. -/
lemma Layer.pick (l : Layer G S T) (no : Free G) (W : Finset V)
    (tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c →
      a ∈ W → b ∈ W → False) :
    ∃ I ⊆ S, Stable G I ∧ S.card ≤ 3 * I.card ∧ S.card + (S ∩ W).card ≤ 4 * I.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · exact ⟨∅,Subset.rfl,by simp [Stable]⟩
    have step : ∃ x ∈ S, ∃ D ⊆ S, x ∈ D ∧ row G S x ⊆ D ∧
        D.card ≤ 3 ∧ D.card + (D ∩ W).card ≤ 4 := by
      by_cases small : ∃ x ∈ S, deg G S x ≤ 1
      · obtain ⟨x,hx,h⟩ := small
        let D := insert x (row G S x)
        have hd : D.card ≤ 2 := (card_insert_le _ _).trans (Nat.succ_le_succ h)
        have := card_le_card (inter_subset_left (s₁ := D) (s₂ := W))
        exact ⟨x,hx,D,insert_subset hx (filter_subset _ _),mem_insert_self ..,
          subset_insert ..,by omega,by omega⟩
      push Not at small
      obtain ⟨b,hb,c,hc,yb,yc,bc,r⟩ := l.dense no small hy
      have size : ({y,b,c} : Finset V).card = 3 := by simp [yb.ne,yc.ne,bc.ne]
      have mid : (({y,b,c} : Finset V) ∩ W).card ≤ 1 := by
        have h₁ := tri y hy b hb c hc yb yc bc
        have h₂ := tri y hy c hc b hb yc yb bc.symm
        have h₃ := tri b hb c hc y hy bc yb.symm yc.symm
        rw [card_le_one]
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      refine ⟨y,hy,{y,b,c},insert_subset hy (insert_subset hb (singleton_subset_iff.mpr hc)),
        mem_insert_self ..,?_,by omega,by omega⟩
      intro d hd
      obtain ⟨ds,yd⟩ := mem_row.mp hd
      simp only [mem_insert,mem_singleton]
      exact .inr (r d ds yd)
    obtain ⟨x,hx,D,ds,xd,sub,n,m⟩ := step
    have ss : S \ D ⊂ S := ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad hx)).2 xd⟩
    obtain ⟨I,si,ind,p,q⟩ := ih _ ss (l.sub ss.1)
      (fun a ha b hb c hc => tri a (ss.1 ha) b (ss.1 hb) c (ss.1 hc))
    have h := card_sdiff_add_card_eq_card ds
    have j := card_sdiff_add_card_eq_card (show D ∩ W ⊆ S ∩ W from inter_subset_inter_right ds)
    rw [show (S ∩ W) \ (D ∩ W) = (S \ D) ∩ W by ext; simp; tauto] at j
    have xi : x ∉ I := fun u => (mem_sdiff.mp (si u)).2 xd
    have := card_insert_of_notMem xi
    exact ⟨insert x I,insert_subset hx (si.trans ss.1),
      ind.add (fun z hz xz => (mem_sdiff.mp (si hz)).2
        (sub (mem_row.mpr ⟨ss.1 (si hz),xz⟩))),by omega,by omega⟩

lemma Layer.ind (l : Layer G S T) (no : Free G) :
    ∃ I ⊆ S, Stable G I ∧ S.card ≤ 3 * I.card := by
  obtain ⟨I,h,i,n,_⟩ := l.pick no ∅ (by simp)
  exact ⟨I,h,i,n⟩

lemma Layer.outside (l : Layer G S T) (no : Free G) (cap : Cap G S k)
    (x : V) (xs : x ∉ S) (xt : x ∉ T) : deg G S x ≤ 4*k - S.card := by
  have ht (a) (ha : a ∈ S) (b) (hb : b ∈ S) (c) (hc : c ∈ S)
      (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
      (ax : a ∈ row G S x) (bx : b ∈ row G S x) : False := by
    obtain ⟨v,hv,av⟩ := l.hit a ha
    exact no.five (mem_row.mp ax).2 av (l.follow ha hc ac hv av).symm bc.symm
      (mem_row.mp bx).2.symm (fun e => xt (e ▸ hv)) (fun e => xs (e ▸ hc))
      ac.ne ab.ne (apart l.dis.symm hv hb)
  obtain ⟨I,si,i,_,n⟩ := l.pick no (row G S x) ht
  rw [inter_eq_right.mpr (show row G S x ⊆ S from filter_subset _ _)] at n
  have := cap _ si i
  unfold deg
  omega

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma layer_at (G : SimpleGraph V) (h : ∀ y ∈ S, G.Adj a y) : Layer G S {a} := by
  classical
  exact ⟨disjoint_singleton_right.mpr fun ha => (h _ ha).ne rfl,
    fun y hy => ⟨a,mem_singleton_self _,(h _ hy).symm⟩,by simp⟩

/-- With independence number at most two, either a four-clique splits off
another clique, or every vertex has at most four neighbors and three nonneighbors. -/
lemma Free.two (no : Free G) (cap : Cap G S 2) : S.card ≤ 8 := by
  by_cases big : ∃ D ⊆ S, D.card = 4 ∧ Complete G D
  · obtain ⟨D,ds,n,cl⟩ := big
    have co : Complete G (S \ D) := by
      intro x hx y hy xy
      obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
      obtain ⟨ys,yd⟩ := mem_sdiff.mp hy
      have x1 := no.clique_row cl n.ge xd
      have y1 := no.clique_row cl n.ge yd
      have u := card_union_le (row G D x) (row G D y)
      have p := le_card_sdiff (row G D x ∪ row G D y) D
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D \ (row G D x ∪ row G D y)).card by
        unfold deg at x1 y1; omega)
      simp only [mem_sdiff,mem_union,mem_row,not_or] at hz
      by_contra h
      have st : Stable G {x,y,z} := Stable.add (Stable.add (by simp [Stable])
        (by simp [show ¬ G.Adj y z from fun e => hz.2.2 ⟨hz.1,e⟩])) (by simp [h,show ¬ G.Adj x z from fun e => hz.2.1 ⟨hz.1,e⟩])
      have h3 := cap _ (insert_subset xs (insert_subset ys (singleton_subset_iff.mpr (ds hz.1)))) st
      simp [xy,show x ≠ z from fun e => xd (e ▸ hz.1),
        show y ≠ z from fun e => yd (e ▸ hz.1)] at h3
    have := no.clique_size co
    have := card_sdiff_add_card_eq_card ds
    omega
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  let N := row G S x
  have ns : N ⊆ S := filter_subset _ _
  have xn : x ∉ N := by simp [N]
  have tr (a) (ha : a ∈ N) (b) (hb : b ∈ N) (c) (hc : c ∈ N)
      (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
    have xa := (mem_row.mp ha).2
    have xb := (mem_row.mp hb).2
    have xc := (mem_row.mp hc).2
    refine big ⟨{x,a,b,c},insert_subset hx (insert_subset (ns ha)
      (insert_subset (ns hb) (singleton_subset_iff.mpr (ns hc)))),?_,?_⟩
    · simp [xa.ne,xb.ne,xc.ne,ab.ne,ac.ne,bc.ne]
    · simp only [Complete,mem_insert,mem_singleton]
      have := xa.symm
      have := xb.symm
      have := xc.symm
      have := ab.symm
      have := ac.symm
      have := bc.symm
      grind
  have l := layer_at (S := N) (a := x) G fun _ h => (mem_row.mp h).2
  obtain ⟨I,si,i,_,sz⟩ := l.pick no N (fun a ha b hb c hc ab ac bc _ _ => tr a ha b hb c hc ab ac bc)
  rw [inter_self] at sz
  have := cap _ (si.trans ns) i
  let R := S \ insert x N
  have rs : R ⊆ S := sdiff_subset
  have cr : Cap G R 1 := by
    apply cap.reduce (I := {x}) (union_subset (singleton_subset_iff.mpr hx) rs) (by simp [Stable])
    · simp [R]
    · simp only [mem_singleton,forall_eq]
      intro y hy e
      exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_row.mpr ⟨rs hy,e⟩))
  have lt : R.card < 4 := by
    by_contra! ge
    exact big ⟨R,rs,le_antisymm (no.clique_size cr.complete) ge,cr.complete⟩
  have cnt : R.card + (insert x N).card = S.card := card_sdiff_add_card_eq_card (insert_subset hx ns)
  rw [card_insert_of_notMem xn] at cnt
  omega

end OffDiagOdd.C5
