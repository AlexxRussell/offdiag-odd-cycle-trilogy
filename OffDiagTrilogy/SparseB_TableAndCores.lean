module

public import OffDiagTrilogy.SparseBranchB_Core

@[expose] public section

/-! # Sparse branch B — the remainder table and the two core closures -/

namespace R3C9BranchB

open SimpleGraph Finset

set_option maxHeartbeats 1600000

def Fsparse : ℕ → ℕ
  | 11 => 35 | 12 => 39 | 13 => 43 | 14 => 52 | 15 => 56 | 16 => 60
  | 17 => 70 | 18 => 81 | 19 => 89 | 20 => 97 | 21 => 105 | 22 => 113 | 23 => 121
  | n  => 4 * (n - 1)

variable {G : Graph} [DecidableRel G.Adj] {S A B : VS} {f : Label} {x : V}

/-! ## Removing a shortest long cycle in the absence of a ten-cycle -/

private lemma long_exists (sp : Sparse G) (hn : ¬ HasC G S 10) (h : ¬ Short G S) :
    ∃ n, 11 ≤ n ∧ HasC G S n ∧ First G S n := by
  obtain ⟨n,lo,c,first⟩ := shortest h
  have n9 : n ≠ 9 := by rintro rfl; exact noNine sp.no S c
  have n10 : n ≠ 10 := by rintro rfl; exact hn c
  exact ⟨n,by omega,c,first⟩

private lemma small_no_ten (eg : EGHyp) (ch : ChordCertHyp) (sp : Sparse G)
    (hn : ¬ HasC G S 10) (hi : S.card ≤ 13) :
    edges G S ≤ 4 * S.card ∧ (9 ≤ S.card →
      edges G S ≤ if S.card ≤ 10 then 4*S.card - 7 else 4*S.card - 9) := by
  by_cases sh : Short G S
  · exact ⟨(short_bound eg sh).trans (by omega), fun lo => short_small eg sh lo hi⟩
  obtain ⟨n,lo,⟨g,c⟩,first⟩ := long_exists sp hn sh
  have h := (remove_long ch c lo first).1
  have cr : (S \ verts g).card = S.card - n := by
    rw [card_sdiff_of_subset c.sub, vc c.inj]
  have e := complete_bound G (S \ verts g)
  have r : 2 * edges G (S \ verts g) ≤ 2 * 1 :=
    e.trans (Nat.mul_le_mul (by omega) (by omega))
  have := c.le
  constructor
  · omega
  · intro; split <;> omega

private lemma long_remainder (eg : EGHyp) (ch : ChordCertHyp) (sp : Sparse G)
    (hn : ¬ HasC G S 10) (hi : S.card ≤ 23)
    {n : ℕ} {g : Fin n → V} (c : Cyc G S g) (lo : 11 ≤ n) :
    edges G (S \ verts g) ≤ 4 * (S \ verts g).card ∧
    edges G (S \ verts g) ≤ 39 := by
  have cr : (S \ verts g).card = S.card - n := by
    rw [card_sdiff_of_subset c.sub, vc c.inj]
  obtain ⟨h,k⟩ := small_no_ten eg ch sp (S := S \ verts g)
    (fun ⟨_,d⟩ => hn ⟨_,d.mono sdiff_subset⟩) (by omega)
  refine ⟨h,?_⟩
  by_cases b : 9 ≤ (S \ verts g).card
  · specialize k b
    split at k <;> omega
  · omega

theorem no_c10_card23_le_91 {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (sp : Sparse G)
    {S : VS} (hcard : S.card = 23) (hno10 : ¬ HasC G S 10) :
    edges G S ≤ 91 := by
  by_cases sh : Short G S
  · have := short_bound eg sh; omega
  obtain ⟨n,lo,⟨g,c⟩,first⟩ := long_exists sp hno10 sh
  have r := (long_remainder eg ch sp hno10 (by omega) c lo).2
  have cr : (S \ verts g).card = 23 - n := by
    rw [card_sdiff_of_subset c.sub, vc c.inj, hcard]
  have := c.le
  obtain ⟨h,k,_⟩ := remove_long ch c lo first
  by_cases e : n = 11
  · rcases k e with b|b <;> omega
  · omega

/-! ## Maximum ten-cycles and the attachment dichotomy -/

private def Alternates (G : Graph) (f : Label) : Prop :=
  ∀ i j, G.Adj (f i) (f j) → parity i ≠ parity j

omit [DecidableRel G.Adj] in
private lemma side_ind (h : Alternates G f) (p : Bool) : Ind G (side f p) := by
  intro u hu v hv e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact h i j e ((pm.mp hi).trans (pm.mp hj).symm)

private lemma ten_bound (cert : C10CertHyp) (sp : Sparse G) (c : Cyc G S f) :
    edges G (verts f) ≤ 21 := by
  rcases classify sp cert c with r|ex
  · have a := side_ind (G := G) (f := f) r.1
    have b := sp.dense _ _ (sd c false) (sc c _) (sc c _) (a _) (a _)
    rw [← su f false, split_edges G (sd c false), no_edges G (a _), no_edges G (a _)]
    omega
  · have := ex.A
    rw [ec c] at this
    omega

-- A distance-four chord has a seven-edge detour with both endpoints
-- of either prescribed parity. The indices are offsets from its first end.
private def detour (same : Bool) : Fin 8 → I :=
  if same then ![2,1,0,4,5,6,7,8] else ![1,0,4,5,6,7,8,9]

private lemma full_alternates (sp : Sparse G) (c : Cyc G S f) (xo : x ∉ verts f)
    {p : Bool} (full : mask G f x = part p) : Alternates G f := by
  have no4 (a : I) (e : G.Adj (f a) (f (a+4))) : False := by
    let d := detour (decide (parity a = p))
    let q : Fin 8 → I := fun j => a + d j
    have ends : ∀ (i : I) (b : Bool),
        parity (i + detour (decide (parity i = b)) 0) = b ∧
        parity (i + detour (decide (parity i = b)) 7) = b := by decide
    have touch (j : I) (hj : parity j = p) : G.Adj x (f j) :=
      mm.mp (full.symm ▸ pm.mpr hj)
    apply sp.no
    apply cycle9_of_ext1_path7 xo (touch _ (ends a p).1) (touch _ (ends a p).2)
    refine ⟨f ∘ q, c.inj.comp ?_, fun i => vm f _, rfl, rfl, ?_⟩
    · exact fun i j h => (by decide :
        ∀ (b : Bool) (i j : Fin 8), detour b i = detour b j → i = j)
        _ i j (add_left_cancel h)
    · intro i
      change G.Adj (f (a + d i.castSucc)) (f (a + d i.succ))
      have steps : ∀ (b : Bool) (j : Fin 7),
          detour b j.succ = detour b j.castSucc + 1 ∨
          detour b j.castSucc = detour b j.succ + 1 ∨
          (detour b j.castSucc = 0 ∧ detour b j.succ = 4) := by decide
      rcases steps (decide (parity a = p)) i with h|h|⟨h,k⟩
      · unfold d; rw [h,← add_assoc]; exact c.ten _
      · unfold d; rw [h,← add_assoc]; exact (c.ten _).symm
      · unfold d; rw [h,k,add_zero]; exact e
  intro i j e he
  have ne : i ≠ j := fun h => e.ne (congrArg f h)
  have cases10 : ∀ i j : I, parity i = parity j → i ≠ j →
      Dist 8 i j ∨ j = i+4 ∨ i = j+4 := by decide
  rcases cases10 i j he ne with h|rfl|rfl
  · exact noNine sp.no _ (closePath (dist_path c (by decide) h) e.symm)
  · exact no4 _ e
  · exact no4 _ e.symm

private lemma low_opposite (sp : Sparse G) (c : Cyc G S f) (alt : Alternates G f)
    (p : Bool) : ∃ v ∈ part (!p), deg (G.comap f) univ v < 5 := by
  by_contra! h
  have a := side_ind alt
  have b := sp.dense _ _ (sd c p) (sc c _) (sc c _) (a _) (a _)
  have k : 5 * 5 ≤ crossEdges G (side f (!p)) (verts f) := by
    rw [crossEdges_eq_sum_deg]
    calc
      5 * 5 = ∑ _ ∈ side f (!p), (5 : ℕ) := by simp [sc c]
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        change 5 ≤ deg G (univ.image f) (f i)
        rw [deg_image G f c.inj]
        exact h i hi
  rw [← su f p, crossEdges_union_right G (sd c p), crossEdges_comm G (side f (!p)) (side f p),
    show crossEdges G (side f (!p)) (side f (!p)) = 0 from orderedEdgesIn_indep_eq_zero G (a _)] at k
  omega

-- Replacing a low-degree vertex on the opposite side by x preserves every
-- old edge on the labels. This also works when maximizing over regular cycles.
private lemma improve_ten (sp : Sparse G) (c : Cyc G S f) (hx : x ∈ S \ verts f)
    (hd : 5 ≤ (mask G f x).card) :
    ∃ g : Label, Cyc G S g ∧ G.comap f ≤ G.comap g ∧ Alternates G g ∧
      edges G (verts f) < edges G (verts g) := by
  obtain ⟨xs,xo⟩ := mem_sdiff.mp hx
  obtain ⟨p,full⟩ := mask_five sp c xo hd
  have alt := full_alternates sp c xo full
  obtain ⟨v,hv,low⟩ := low_opposite sp c alt p
  have pv := pm.mp hv
  have touch (i : I) : G.Adj x (f i) ↔ parity v ≠ parity i := by
    rw [← mm, full, pm, pv]
    cases p <;> cases parity i <;> decide
  let g : Label := fun i => if i = v then x else f i
  have xi (i : I) : x ≠ f i := fun e => xo (e.symm ▸ vm f i)
  have gi : Function.Injective g := by
    intro i j e
    unfold g at e
    split_ifs at e with h k k
    · exact h.trans k.symm
    · exact (xi _ e).elim
    · exact (xi _ e.symm).elim
    · exact c.inj e
  have sub : G.comap f ≤ G.comap g := by
    intro i j e
    change G.Adj (g i) (g j)
    have ne := alt i j e
    unfold g
    split_ifs with h k k
    · exact (ne (by rw [h,k])).elim
    · exact (touch j).mpr (h ▸ ne)
    · exact ((touch i).mpr (k ▸ ne.symm)).symm
    · exact e
  have cg : Cyc G S g := by
    refine ⟨gi, fun i => ?_, fun i => sub (show (G.comap f).Adj i (step i) from c.adj i)⟩
    unfold g; split <;> first | exact xs | exact c.mem _
  refine ⟨g,cg,sub,?_,?_⟩
  · intro i j e
    unfold g at e
    split_ifs at e with h k k
    · exact (e.ne rfl).elim
    · rw [h]; exact (touch j).mp e
    · rw [k]; exact ((touch i).mp e.symm).symm
    · exact alt _ _ e
  · have eq : verts g = insert x ((verts f).erase (f v)) := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        unfold g
        split
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.mpr ⟨c.inj.ne (by assumption),vm f _⟩)
      · rw [vc gi, card_insert_of_notMem (fun h => xo (mem_of_mem_erase h)),
          card_erase_of_mem (vm f v), vc c.inj]
    have h := swap_gain c xo v
    have nv : v ∉ part p := fun hv' => disjoint_left.mp (pd p) hv' hv
    dsimp only at h
    rw [← eq, full, erase_eq_of_notMem nv, pc] at h
    omega

/-- Theorem 3.2 in the sparse branch. Maximality is in the set containing x. -/
theorem c10_ext_deg_le_4 (sp : Sparse G) (m : MaxTen G S f) (hx : x ∈ S \ verts f) :
    (mask G f x).card ≤ 4 := by
  by_contra! h
  obtain ⟨g,c,_,_,lt⟩ := improve_ten sp m.1 hx h
  exact lt.not_ge (m.2 g c)

private lemma remove_ten (cert : C10CertHyp) (sp : Sparse G) (m : MaxTen G S f) :
    edges G S ≤ 21 + 4 * (S \ verts f).card + edges G (S \ verts f) := by
  have a := ten_bound cert sp m.1
  have b := cut_bound G (A := S \ verts f) (B := verts f) (k := 4) (by
    intro z hz
    rw [← mc m.1]
    exact c10_ext_deg_le_4 sp m hz)
  rw [split_sub G m.1.sub]
  omega

private lemma small_edges (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp)
    (sp : Sparse G) (lo : 9 ≤ S.card) (hi : S.card ≤ 13) :
    edges G S ≤ if S.card ≤ 10 then 4*S.card - 7 else 4*S.card - 9 := by
  by_cases hn : HasC G S 10
  · obtain ⟨g,m⟩ := maximal hn
    have a := remove_ten cert sp m
    have cr : (S \ verts g).card = S.card - 10 := by
      rw [card_sdiff_of_subset m.1.sub, vc m.1.inj]
    have e : 2 * edges G (S \ verts g) ≤ 3 * 2 :=
      (complete_bound G _).trans (Nat.mul_le_mul (by omega) (by omega))
    have := m.1.le
    split <;> omega
  · exact (small_no_ten eg ch sp hn hi).2 lo

/-! ## The sparse remainder table (Lemma 9.1) -/

private lemma table_arith (n : ℕ) (lo : 14 ≤ n) (hi : n ≤ 23) :
    4 * (n - 1) ≤ Fsparse n ∧
    17 + 7 * (n - 11) ≤ Fsparse n ∧
    21 + 4 * (n - 10) +
      (if n ≤ 18 then (n - 10) * (n - 11) / 2
       else if n ≤ 20 then 4 * (n - 10) - 7 else 4 * (n - 10) - 9) ≤ Fsparse n := by
  interval_cases n <;> decide

theorem f_sparse_bound {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    {S : VS} (hlo : 11 ≤ S.card) (hhi : S.card ≤ 23) :
    edges G S ≤ Fsparse S.card := by
  by_cases small : S.card ≤ 13
  · have h := small_edges eg ch cert sp (show 9 ≤ S.card by omega) small
    rw [if_neg (by omega)] at h
    exact h.trans (by interval_cases k : S.card <;> decide)
  obtain ⟨short,long,ten⟩ := table_arith S.card (by omega) hhi
  by_cases hn : HasC G S 10
  · obtain ⟨g,m⟩ := maximal hn
    have cr : (S \ verts g).card = S.card - 10 := by
      rw [card_sdiff_of_subset m.1.sub, vc m.1.inj]
    refine (remove_ten cert sp m).trans (le_trans ?_ ten)
    rw [cr]
    apply Nat.add_le_add_left
    split
    · have b := complete_bound G (S \ verts g)
      rw [cr, Nat.sub_sub] at b
      rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
      exact b
    · have b := small_edges eg ch cert sp (S := S \ verts g) (by omega) (by omega)
      rw [cr] at b
      split at b <;> split <;> omega
  by_cases sh : Short G S
  · exact (short_bound eg sh).trans short
  obtain ⟨n,lo,⟨g,c⟩,first⟩ := long_exists sp hn sh
  have r := (long_remainder eg ch sp hn hhi c lo).1
  have cr : (S \ verts g).card = S.card - n := by
    rw [card_sdiff_of_subset c.sub, vc c.inj]
  have := c.le
  have h := (remove_long ch c lo first).1
  omega

/-! ## Regular ten-cycles (Proposition 9.2) -/

omit [DecidableRel G.Adj] in
private lemma reg_extend {g : Label} (reg : Reg G f) (sub : G.comap f ≤ G.comap g)
    (alt : Alternates G g) : Reg G g := by
  have extend {i j : I} {k : ℕ} (h : HasSimplePathIn (G.comap f) univ k i j) :
      HasSimplePathIn (G.comap g) univ k i j := by
    obtain ⟨q,inj,mem,s,t,a⟩ := h
    exact ⟨q,inj,mem,s,t,fun l => sub (a l)⟩
  refine ⟨alt, fun i j ne => ?_⟩
  obtain ⟨same,opp⟩ := reg.2 i j ne
  exact ⟨fun h => ⟨extend (same h).1,extend (same h).2⟩,
         fun h => ⟨extend (opp h).1,extend (opp h).2⟩⟩

omit [DecidableRel G.Adj] in
private lemma regular_paths (c : Cyc G S f) (reg : Reg G f) :
    CorePaths G (side f false) (side f true) 4 := by
  classical
  have lift {i j : I} {k : ℕ} (h : HasSimplePathIn (G.comap f) univ k i j) :
      HasSimplePathIn G (side f false ∪ side f true) k (f i) (f j) := by
    rw [show side f false ∪ side f true = verts f from su f false]
    exact path_map f c.inj (fun _ _ => vm f _) (fun _ _ e => e) h
  have same (p : Bool) (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ 6) (ev : Even k)
      (u : V) (hu : u ∈ side f p) (v : V) (hv : v ∈ side f p) (ne : u ≠ v) :
      HasSimplePathIn G (side f false ∪ side f true) k u v := by
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hv
    obtain ⟨a,b⟩ := (reg.2 i j (fun e => ne (congrArg f e))).1
      ((pm.mp hi').trans (pm.mp hj').symm)
    obtain ⟨m,hm⟩ := ev
    rcases (show k = 4 ∨ k = 6 by omega) with rfl|rfl
    · exact lift a
    · exact lift b
  have a := side_ind (G := G) (f := f) reg.1
  refine ⟨sd c false,a _,a _,same _,same _,?_⟩
  intro k lo hi odd u hu v hv
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hv
  have ne : parity i ≠ parity j := by rw [pm.mp hi',pm.mp hj']; decide
  obtain ⟨a5,a7⟩ := (reg.2 i j (fun e => ne (congrArg parity e))).2 ne
  obtain ⟨m,hm⟩ := odd
  rcases (show k = 5 ∨ k = 7 by omega) with rfl|rfl
  · exact lift a5
  · exact lift a7

-- All vertices outside A ∪ B pay one edge, with a separate allowance
-- for those having at least two neighbors on one side.
private lemma cut_allowance {W : VS} {a b : ℕ} (hd : Disjoint A B)
    (sep : ∀ z ∈ W, deg G A z = 0 ∨ deg G B z = 0)
    (da : ∀ z ∈ W, deg G A z ≤ 1 + a) (db : ∀ z ∈ W, deg G B z ≤ 1 + b) :
    crossEdges G W (A ∪ B) ≤ W.card +
      (W.filter fun z => 2 ≤ deg G A z).card * a +
      (W.filter fun z => 2 ≤ deg G B z).card * b := by
  rw [crossEdges_eq_sum_deg]
  calc
    _ ≤ ∑ z ∈ W, (1 + (if 2 ≤ deg G A z then a else 0) +
        (if 2 ≤ deg G B z then b else 0)) := by
      apply sum_le_sum
      intro z hz
      rw [show ((A ∪ B).filter (G.Adj z)).card = _ from deg_union G hd z]
      have h := da z hz
      have k := db z hz
      rcases sep z hz with h'|h' <;> split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp

private lemma degree_separation (sp : Sparse G) {L : ℕ} (le : L ≤ 6)
    (hc : CorePaths G A B L) (ha : x ∉ A) (hb : x ∉ B) :
    deg G A x = 0 ∨ deg G B x = 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
  exact expand_core_separation sp.no le hc ha hb (mem_filter.mp hi).1 (mem_filter.mp hj).1
    ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

private def high (G : Graph) [DecidableRel G.Adj] (A B D : VS) : VS :=
  univ.filter fun z => z ∉ A ∧ z ∉ B ∧ 2 ≤ deg G D z

private lemma high_eq (A B D : VS) :
    ((univ \ (A ∪ B)).filter fun z => 2 ≤ deg G D z) = high G A B D := by
  ext z; simp [high, and_assoc]

private lemma high_disj (A B D : VS) :
    Disjoint A (high G A B D) ∧ Disjoint B (high G A B D) :=
  ⟨disjoint_right.mpr fun _ h => (mem_filter.mp h).2.1,
   disjoint_right.mpr fun _ h => (mem_filter.mp h).2.2.1⟩

private lemma expanded_cut (sp : Sparse G) (hc : CorePaths G A B 6) {a b : ℕ}
    (da : ∀ z ∈ (univ \ (A ∪ B)), deg G A z ≤ 1 + a)
    (db : ∀ z ∈ (univ \ (A ∪ B)), deg G B z ≤ 1 + b) :
    crossEdges G (univ \ (A ∪ B)) (A ∪ B) ≤
      (univ \ (A ∪ B)).card + (12 - B.card)*a + (12 - A.card)*b := by
  have sep (z : V) (hz : z ∈ univ \ (A ∪ B)) : deg G A z = 0 ∨ deg G B z = 0 := by
    have out := (mem_sdiff.mp hz).2
    exact degree_separation sp le_rfl hc (fun h => out (mem_union_left _ h))
      (fun h => out (mem_union_right _ h))
  have cut := cut_allowance hc.disj sep da db
  rw [high_eq, high_eq] at cut
  obtain ⟨_,ia,ib⟩ := expand_core_indep sp.no le_rfl hc
  have sa := sp.alpha (A ∪ high G A B B) ia
  have sb := sp.alpha (B ∪ high G A B A) ib
  rw [card_union_of_disjoint (high_disj A B B).1] at sa
  rw [card_union_of_disjoint (high_disj A B A).2] at sb
  exact cut.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right a (by omega)) _)
    (Nat.mul_le_mul_right b (by omega)))

private lemma regular_arith {x y w : ℕ} (hx : x ≤ 7) (hy : y ≤ 7) (hw : 11 ≤ w)
    (eq : w + x + y = 23) :
    21 + y*x + (y+x)*4 + Fsparse w + (w + (7-x)*y + (7-y)*x) ≤ 175 := by
  have check : ∀ i j : Fin 8, i.val + j.val ≤ 12 →
      21 + j.val*i.val + (j.val+i.val)*4 + Fsparse (23-i.val-j.val) +
        (23-i.val-j.val + (7-i.val)*j.val + (7-j.val)*i.val) ≤ 175 := by decide
  rw [show w = 23-x-y by omega]
  exact check ⟨x,by omega⟩ ⟨y,by omega⟩ (by dsimp; omega)

private lemma expanded_inside (sp : Sparse G) (hc : CorePaths G A B 4)
    (start : edges G (A ∪ B) ≤ 21)
    (ext : ∀ z ∉ A ∪ B, deg G (A ∪ B) z ≤ 4) :
    let X := high G A B A
    let Y := high G A B B
    edges G ((A ∪ Y) ∪ (B ∪ X)) ≤ 21 + Y.card*X.card + (Y.card+X.card)*4 := by
  intro X Y
  have hc' : CorePaths G (A ∪ Y) (B ∪ X) 6 := expand_core_preserve_paths sp.no le_rfl hc
  have xy : Disjoint Y X := hc'.disj.mono subset_union_right subset_union_right
  have iy : Ind G Y := fun u hu v hv => hc'.indP _ (mem_union_right _ hu)
    _ (mem_union_right _ hv)
  have ix : Ind G X := fun u hu v hv => hc'.indQ _ (mem_union_right _ hu)
    _ (mem_union_right _ hv)
  have old : Disjoint (A ∪ B) (Y ∪ X) :=
    disjoint_union_right.mpr ⟨disjoint_union_left.mpr (high_disj A B B),
      disjoint_union_left.mpr (high_disj A B A)⟩
  have k := cut_bound G (A := Y ∪ X) (B := A ∪ B) (k := 4) fun z hz =>
    ext z (disjoint_right.mp old hz)
  rw [card_union_of_disjoint xy, crossEdges_comm] at k
  rw [show (A ∪ Y) ∪ (B ∪ X) = (A ∪ B) ∪ (Y ∪ X) by ac_rfl, split_edges G old,
      split_edges G xy, no_edges G iy, no_edges G ix]
  have := crossEdges_le_card_mul_card G Y X
  omega

private lemma regular_count (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp)
    (sp : Sparse G) (hc : CorePaths G A B 4) (ca : A.card = 5) (cb : B.card = 5)
    (start : edges G (A ∪ B) ≤ 21)
    (ext : ∀ z ∉ A ∪ B, deg G (A ∪ B) z ≤ 4) : G.edgeFinset.card ≤ 175 := by
  let X := high G A B A
  let Y := high G A B B
  let P := A ∪ Y
  let Q := B ∪ X
  let W := univ \ (P ∪ Q)
  have hc' : CorePaths G P Q 6 := expand_core_preserve_paths sp.no le_rfl hc
  have cp : P.card = 5 + Y.card := by
    rw [show P = A ∪ Y from rfl, card_union_of_disjoint (high_disj A B B).1,ca]
  have cq : Q.card = 5 + X.card := by
    rw [show Q = B ∪ X from rfl, card_union_of_disjoint (high_disj A B A).2,cb]
  have cx : X.card ≤ 7 := by have := sp.alpha Q hc'.indQ; omega
  have cy : Y.card ≤ 7 := by have := sp.alpha P hc'.indP; omega
  have cw : W.card + X.card + Y.card = 23 := by
    have l := card_le_univ (P ∪ Q)
    rw [card_union_of_disjoint hc'.disj, Fintype.card_fin] at l
    rw [show W = univ \ (P ∪ Q) from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, card_union_of_disjoint hc'.disj]
    omega
  have lo : 11 ≤ W.card := (remainder_ge_11 sp.no sp.alpha le_rfl hc').1
  have inside : edges G (P ∪ Q) ≤ 21 + Y.card*X.card + (Y.card+X.card)*4 :=
    expanded_inside sp hc start ext
  have old (z : V) (hz : z ∈ W) : deg G A z ≤ 1 ∧ deg G B z ≤ 1 := by
    have out := (mem_sdiff.mp hz).2
    have ha : z ∉ A := fun h => out (mem_union_left _ (mem_union_left _ h))
    have hb : z ∉ B := fun h => out (mem_union_right _ (mem_union_left _ h))
    constructor <;> by_contra! d
    · exact out (mem_union_right _ (mem_union_right _
        (show z ∈ X from mem_filter.mpr ⟨mem_univ _,ha,hb,d⟩)))
    · exact out (mem_union_left _ (mem_union_right _
        (show z ∈ Y from mem_filter.mpr ⟨mem_univ _,ha,hb,d⟩)))
  have cut := expanded_cut sp hc' (a := Y.card) (b := X.card)
    (fun z hz => (deg_add G (show A ⊆ P from subset_union_left) z).trans (by
      have := (old z hz).1; omega))
    (fun z hz => (deg_add G (show B ⊆ Q from subset_union_left) z).trans (by
      have := (old z hz).2; omega))
  rw [show 12 - Q.card = 7 - X.card by omega,show 12 - P.card = 7 - Y.card by omega] at cut
  have rem := f_sparse_bound eg ch cert sp lo (by omega)
  rw [← on_all, split_sub G (subset_univ (P ∪ Q))]
  exact (Nat.add_le_add (Nat.add_le_add inside rem) cut).trans (regular_arith cx cy lo cw)

theorem regular_c10_le_175 {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    (hreg : ∃ f : Label, Cyc G univ f ∧ Reg G f) :
    G.edgeFinset.card ≤ 175 := by
  obtain ⟨g,⟨c,r⟩,best⟩ := maximize (fun g : Label => Cyc G univ g ∧ Reg G g)
    (fun g => edges G (verts g)) hreg
  refine regular_count eg ch cert sp (regular_paths c r) (sc c _) (sc c _) ?_ ?_
  · rw [show side g false ∪ side g true = verts g from su g false]
    exact ten_bound cert sp c
  · rw [show side g false ∪ side g true = verts g from su g false]
    intro z hz
    rw [← mc c]
    by_contra! h
    obtain ⟨g',c',sub,alt,lt⟩ := improve_ten sp c (mem_sdiff.mpr ⟨mem_univ _,hz⟩) h
    exact lt.not_ge (best g' ⟨c',reg_extend r sub alt⟩)

/-! ## The four-vertex core with one internal edge (Proposition 9.3) -/

section FourSix

variable {B0 : VS} {y z : V}

private lemma no_ring (sp : Sparse G) {u v w a b c d e f : V}
    (distinct : [u,v,w,a,b,c,d,e,f].Nodup)
    (uv : G.Adj u v) (vw : G.Adj v w) (wa : G.Adj w a) (ab : G.Adj a b)
    (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f)
    (fu : G.Adj f u) : False := by
  refine sp.no (mkCopyCycle9 [u,v,w,a,b,c,d,e,f].get
    (List.nodup_iff_injective_get.mp distinct) ?_)
  intro i
  fin_cases i <;> assumption

private lemma spare_three (hB0 : B0.card = 6) (x y : V) :
    ∃ b ∈ B0, ∃ c ∈ B0, ∃ d ∈ B0,
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y := by
  have h : 3 ≤ ((B0.erase x).erase y).card := by
    have lower (D : VS) (v : V) : D.card ≤ (D.erase v).card + 1 := by
      by_cases hv : v ∈ D
      · rw [card_erase_of_mem hv]; omega
      · rw [erase_eq_of_notMem hv]; omega
    have h2 := lower B0 x
    have h3 := lower (B0.erase x) y
    omega
  obtain ⟨U,us,uc⟩ := le_card_iff_exists_subset_card.mp h
  obtain ⟨q,inj,mem⟩ := enumerate uc
  have hq (i : Fin 3) : q i ≠ y ∧ q i ≠ x ∧ q i ∈ B0 := by
    simpa only [mem_erase] using us (mem i)
  exact ⟨q 0,(hq 0).2.2,q 1,(hq 1).2.2,q 2,(hq 2).2.2,
    inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),
    (hq 0).2.1,(hq 0).1,(hq 1).2.1,(hq 1).1,(hq 2).2.1,(hq 2).1⟩

-- If y has two attachments, an edge xy would complete a nine-cycle
-- as soon as x has even one attachment.
private lemma no_attached_edge (sp : Sparse G) (hd : Disjoint A B0)
    (ha : A.card = 4) (hb : B0.card = 6) (full : ∀ b ∈ B0, ∀ a ∈ A, G.Adj b a)
    (hx : x ∉ A) (hy : y ∉ A) (dx : 1 ≤ deg G A x) (dy : 2 ≤ deg G A y)
    (xy : G.Adj x y) : False := by
  obtain ⟨a,h⟩ := card_pos.mp dx
  obtain ⟨ha',xa⟩ := mem_filter.mp h
  obtain ⟨t,ht,ta⟩ := pick dy a
  obtain ⟨ht',yt⟩ := mem_filter.mp ht
  have rem : 2 ≤ ((A.erase a).erase t).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ta,ht'⟩),card_erase_of_mem ha',ha]
  obtain ⟨r,hr,s,hs,rs⟩ := two rem
  simp only [mem_erase] at hr hs
  obtain ⟨b,hb',c,hc,d,hd',bc,bd,cd,bx,by',cx,cy,dx',dy'⟩ := spare_three hb x y
  have bo := disjoint_right.mp hd hb'
  have co := disjoint_right.mp hd hc
  have do' := disjoint_right.mp hd hd'
  have ne := xy.ne
  refine no_ring sp ?_ xa (full b hb' a ha').symm (full b hb' r hr.2.2)
    (full c hc r hr.2.2).symm (full c hc s hs.2.2) (full d hd' s hs.2.2).symm
    (full d hd' t ht') yt.symm xy.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  and_intros <;> grind only

-- A vertex seeing three of the four core vertices sees at least one
-- end of the chord. Orient the chord so that this end comes last.
private lemma chord_end (ha : A.card = 4) (one : orderedEdgesIn G A = 2)
    (dy : 3 ≤ deg G A y) : ∃ p ∈ A, ∃ q ∈ A, G.Adj p q ∧ G.Adj y q := by
  unfold orderedEdgesIn at one
  obtain ⟨⟨p,q⟩,h⟩ := card_pos.mp (one.symm ▸ (by decide : 0 < (2 : ℕ)))
  obtain ⟨hpq,e⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  change G.Adj p q at e
  by_cases eq : G.Adj y q
  · exact ⟨p,hp,q,hq,e,eq⟩
  by_cases ep : G.Adj y p
  · exact ⟨q,hq,p,hp,e.symm,ep⟩
  have d : Disjoint (A.filter (G.Adj y)) {p,q} := by
    rw [Finset.disjoint_left]
    intro u hu h'
    have a := (mem_filter.mp hu).2
    rcases mem_insert.mp h' with rfl|r
    · exact ep a
    · exact eq (mem_singleton.mp r ▸ a)
  have b := disjoint_sizes (filter_subset _ _) (show ({p,q} : VS) ⊆ A from
    insert_subset hp (singleton_subset_iff.mpr hq)) d
  rw [card_pair e.ne,ha] at b
  unfold deg at dy
  omega

private lemma no_two_heavy (sp : Sparse G) (hd : Disjoint A B0)
    (ha : A.card = 4) (hb : B0.card = 6) (one : orderedEdgesIn G A = 2)
    (full : ∀ b ∈ B0, ∀ a ∈ A, G.Adj b a)
    (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A) (hz' : z ∉ B0)
    (dx : 3 ≤ deg G A x) (dy : 3 ≤ deg G A y)
    (ne : x ≠ y) (zx : G.Adj z x) (zy : G.Adj z y) : False := by
  obtain ⟨p,hp,q,hq,pq,yq⟩ := chord_end ha one dy
  have pn := pq.ne
  have pair : ({p,q} : VS) ⊆ A := insert_subset hp (singleton_subset_iff.mpr hq)
  have left : (A \ {p,q}).card = 2 := by
    rw [card_sdiff_of_subset pair,card_pair pn,ha]
  have ex : ∃ a ∈ A \ {p,q}, G.Adj x a := by
    by_contra! h
    have sub : A.filter (G.Adj x) ⊆ ({p,q} : VS) := by
      intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      by_contra hn
      exact h i (mem_sdiff.mpr ⟨hi,hn⟩) e
    have le := card_le_card sub
    rw [card_pair pn] at le
    unfold deg at dx
    omega
  obtain ⟨a,ha',xa⟩ := ex
  obtain ⟨r,hr,ra⟩ := pick left.ge a
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at ha' hr
  obtain ⟨b,hb',c,hc,_,_,bc,_,_,bx,by',cx,cy,_⟩ := spare_three hb x y
  have bo := disjoint_right.mp hd hb'
  have co := disjoint_right.mp hd hc
  have zn := zx.ne
  have zn' := zy.ne
  refine no_ring sp ?_ xa (full b hb' a ha'.1).symm (full b hb' r hr.1)
    (full c hc r hr.1).symm (full c hc p hp) pq yq.symm zy.symm zx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  and_intros <;> grind only


private lemma four_six_arith {b w : ℕ} (lo : 6 ≤ b) (hi : b ≤ 12)
    (sum : w + b = 29) : 1 + 4*b + Fsparse w + (w + (12-b)) ≤ 175 := by
  rw [show w = 29-b by omega]
  interval_cases b <;> decide

theorem core_4_6_le_175 {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    {A B0 : VS} (hdisj : Disjoint A B0) (hA4 : A.card = 4) (hB0 : B0.card = 6)
    (hone : orderedEdgesIn G A = 2)
    (hfull : ∀ b ∈ B0, ∀ a ∈ A, G.Adj b a) :
    G.edgeFinset.card ≤ 175 := by
  let B := univ.filter fun z => z ∉ A ∧ 3 ≤ deg G A z
  let W := univ \ (A ∪ B)
  have mb {z : V} : z ∈ B ↔ z ∉ A ∧ 3 ≤ deg G A z := by simp [B]
  have mw {z : V} : z ∈ W ↔ z ∉ A ∧ z ∉ B := by simp [W]
  have hd : Disjoint A B := disjoint_right.mpr fun _ h => (mb.mp h).1
  have sub : B0 ⊆ B := by
    intro b hb
    refine mb.mpr ⟨disjoint_right.mp hdisj hb,?_⟩
    rw [deg,filter_true_of_mem (hfull b hb),hA4]
    decide
  have ind (D : VS) (h : ∀ z ∈ D, z ∉ A ∧ 2 ≤ deg G A z) : Ind G D := by
    intro x hx y hy
    obtain ⟨xo,dx⟩ := h x hx
    obtain ⟨yo,dy⟩ := h y hy
    exact no_attached_edge sp hdisj hA4 hB0 hfull xo yo (by omega) dy
  have strong (z : V) (hz : z ∈ B) : z ∉ A ∧ 2 ≤ deg G A z :=
    ⟨(mb.mp hz).1, le_trans (by decide) (mb.mp hz).2⟩
  have ib := ind B strong
  have lo : 6 ≤ B.card := hB0.symm.trans_le (card_le_card sub)
  have hi := sp.alpha B ib
  have sum : W.card + B.card = 29 := by
    rw [show W = univ \ (A ∪ B) from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_union_of_disjoint hd,hA4]
    omega
  -- The vertices with two attachments in W can all be added to B.
  have cap : (W.filter fun z => 2 ≤ deg G A z).card ≤ 12 - B.card := by
    let D := W.filter fun z => 2 ≤ deg G A z
    have dis : Disjoint B D := disjoint_right.mpr fun _ h => (mw.mp (mem_filter.mp h).1).2
    have i : Ind G (B ∪ D) := by
      apply ind
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact strong z h
      · exact ⟨(mw.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have k := sp.alpha _ i
    rw [card_union_of_disjoint dis] at k
    change D.card ≤ _
    omega
  have sep (z : V) (hz : z ∈ W) : deg G A z = 0 ∨ deg G B z = 0 := by
    by_contra! h
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
    obtain ⟨hy,zy⟩ := mem_filter.mp hy
    exact no_attached_edge sp hdisj hA4 hB0 hfull (mw.mp hz).1 (strong y hy).1
      (Nat.pos_of_ne_zero h.1) (strong y hy).2 zy
  have da (z : V) (hz : z ∈ W) : deg G A z ≤ 1 + 1 := by
    by_contra! d
    exact (mw.mp hz).2 (mb.mpr ⟨(mw.mp hz).1,d⟩)
  have db (z : V) (hz : z ∈ W) : deg G B z ≤ 1 + 0 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,zx⟩ := mem_filter.mp hx
    obtain ⟨hy,zy⟩ := mem_filter.mp hy
    by_contra ne
    exact no_two_heavy sp hdisj hA4 hB0 hone hfull (mb.mp hx).1 (mb.mp hy).1
      (mw.mp hz).1 (fun h => (mw.mp hz).2 (sub h)) (mb.mp hx).2 (mb.mp hy).2 ne zx zy
  have cut : crossEdges G W (A ∪ B) ≤ W.card + (12 - B.card) := by
    have c := cut_allowance hd sep da db
    rw [mul_one,mul_zero,add_zero] at c
    exact c.trans (Nat.add_le_add_left cap _)
  have inside : edges G (A ∪ B) ≤ 1 + 4*B.card := by
    rw [split_edges G hd, no_edges G ib, show edges G A = 1 by rw [edges,hone],add_zero]
    exact Nat.add_le_add_left (hA4 ▸ crossEdges_le_card_mul_card G A B) _
  have rem := f_sparse_bound eg ch cert sp (S := W) (by omega) (by omega)
  rw [← on_all,split_sub G (subset_univ (A ∪ B))]
  exact (Nat.add_le_add (Nat.add_le_add inside rem) cut).trans (four_six_arith lo hi sum)

end FourSix

open scoped Classical

def NoThreePureFour (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ (S : VS) (f : Label), MaxTen G S f → ¬ Reg G f →
    ((S \ verts f).filter (fun x => (mask G f x).card = 4 ∧ Pure (mask G f x))).card < 3

theorem three_pure_four_masks_le_175 {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    (h : ¬ NoThreePureFour G) :
    G.edgeFinset.card ≤ 175 := by
  unfold NoThreePureFour at h
  push Not at h
  obtain ⟨S,f,m,nr,many⟩ := h
  let X := (S \ verts f).filter fun x => (mask G f x).card = 4 ∧ Pure (mask G f x)
  change 3 ≤ X.card at many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨xo,sz,p,hp⟩ := mem_filter.mp hx
  let M := mask G f x
  have ex := (classify sp cert m.1).resolve_left nr
  obtain ⟨unique,_,_,one,three⟩ := ex.C M sz (admissible sp m xo Subset.rfl) p hp
  let Y := (univ \ M).filter fun v => ∀ i ∈ M, (G.comap f).Adj v i
  have inj := m.1.inj
  have out (z : V) (hz : z ∈ X) : z ∉ verts f := (mem_sdiff.mp (mem_filter.mp hz).1).2
  have dis : Disjoint (Y.image f) X := by
    apply disjoint_right.mpr
    intro z hz h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact out _ hz (vm f i)
  have six : 6 ≤ (Y.image f ∪ X).card := by
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj]
    change 3 ≤ Y.card at three
    omega
  obtain ⟨B0,sub,card⟩ := le_card_iff_exists_subset_card.mp six
  refine core_4_6_le_175 eg ch cert sp (A := M.image f) ?_
    ((card_image_of_injective _ inj).trans sz) card ((image_edges G f inj M).trans one) ?_
  · apply disjoint_right.mpr
    intro z hz ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rcases mem_union.mp (sub hz) with hy|hx'
    · obtain ⟨j,hj,e⟩ := mem_image.mp hy
      exact (mem_sdiff.mp (mem_filter.mp hj).1).2 (inj e ▸ hi)
    · exact out _ hx' (vm f i)
  · intro z hz a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rcases mem_union.mp (sub hz) with hy|hx'
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hj).2 i hi
    · obtain ⟨hz',sz',_⟩ := mem_filter.mp hx'
      apply mm.mp
      rw [unique _ sz' (admissible sp m hz' Subset.rfl)]
      exact hi


end R3C9BranchB
