module

public import OffDiagTrilogy.SparseBranchB_Core

@[expose] public section

/-! The exceptional ten-cycle cases of the sparse branch, Sections 10 and 11. -/

namespace R3C9BranchB

open SimpleGraph Finset
open scoped Classical

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

def FsparseE : ℕ → ℕ
  | 11 => 35 | 12 => 39 | 13 => 43 | 14 => 52 | 15 => 56 | 16 => 60
  | 17 => 70 | 18 => 81 | 19 => 89 | 20 => 97 | 21 => 105 | 22 => 113 | 23 => 121
  | n  => 4 * (n - 1)

def NoThreePureFourE (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ (S : VS) (f : Label), MaxTen G S f → ¬ Reg G f →
    ((S \ verts f).filter (fun x => (mask G f x).card = 4 ∧ Pure (mask G f x))).card < 3

structure TableCoresHyp (G : Graph) [DecidableRel G.Adj] : Prop where
  no_c10_23 : ∀ S : VS, S.card = 23 → ¬ HasC G S 10 → edges G S ≤ 91
  f_bound : ∀ S : VS, 11 ≤ S.card → S.card ≤ 23 → edges G S ≤ FsparseE S.card
  reg_close : (∃ f : Label, Cyc G univ f ∧ Reg G f) → G.edgeFinset.card ≤ 175
  pure4_close : ¬ NoThreePureFourE G → G.edgeFinset.card ≤ 175

variable {G : Graph} [DecidableRel G.Adj] {S T W : VS} {f g : Label}
  {x y z : V} {A B : Mask} {p : Bool} {k : ℕ}

/-- Two different deletions from a full parity class violate uniqueness in C. -/
theorem ext_deg_le_4_exceptional (sp : Sparse G) (cert : C10CertHyp) (nr : NoReg G)
    (m : MaxTen G S f) (hx : x ∈ S \ verts f) : (mask G f x).card ≤ 4 := by
  by_contra! big
  obtain ⟨p,hp⟩ := mask_five sp m.1 (mem_sdiff.mp hx).2 big
  obtain ⟨i,hi,j,hj,ne⟩ := two (show 2 ≤ (part p).card by rw [pc]; decide)
  have ad (v : I) := admissible sp m hx
    (show (part p).erase v ⊆ mask G f x by rw [hp]; exact erase_subset _ _)
  have sz (v : I) (hv : v ∈ part p) : ((part p).erase v).card = 4 := by
    rw [card_erase_of_mem hv,pc]
  have eq := ((exceptional sp cert nr m.1).C _ (sz i hi) (ad i) p
    (erase_subset _ _)).1 _ (sz j hj) (ad j)
  exact notMem_erase i _ (eq ▸ mem_erase.mpr ⟨ne,hi⟩)

/-! ### A longest path in a graph with no six-vertex path -/

private lemma small_twice (G : Graph) [DecidableRel G.Adj] (h : W.card ≤ 5) :
    edges G W ≤ 2 * W.card := by
  have a := complete_bound G W
  have := Nat.mul_le_mul_left W.card (show W.card - 1 ≤ 4 by omega)
  omega

/-- In minimum degree three a longest path closes up, and its cycle is a
whole component. This only uses the endpoint argument inside the path. -/
private lemma isolated_path_cycle (ne : W.Nonempty)
    (hp : ∀ u ∈ W, ∀ v ∈ W, ¬ HasSimplePathIn G W 5 u v)
    (hd : ∀ x ∈ W, 3 ≤ deg G W x) :
    ∃ D ⊆ W, 0 < D.card ∧ D.card ≤ 5 ∧ crossEdges G (W \ D) D = 0 := by
  obtain ⟨a,ha⟩ := ne
  let P := fun n : Fin 5 => ∃ u v, HasSimplePathIn G W n.val u v
  have e : P 0 := ⟨a,a,fun _ => a,fun i j _ => Fin.ext (by change Fin 1 at i j; omega),
    fun _ => ha,rfl,rfl,fun i => Fin.elim0 i⟩
  obtain ⟨n,⟨u,v,q⟩,mx⟩ := maximize P Fin.val ⟨0,e⟩
  have stop (b w : V) (r : HasSimplePathIn G W (n.val+1) b w) : False := by
    by_cases l : n.val + 1 < 5
    · have := mx ⟨_,l⟩ ⟨b,w,r⟩
      change n.val + 1 ≤ n.val at this
      omega
    rw [show n.val + 1 = 5 by omega] at r
    obtain ⟨t,hi,hm,rfl,rfl,h⟩ := r
    exact hp _ (hm _) _ (hm _) ⟨t,hi,hm,rfl,rfl,h⟩
  obtain ⟨t,hi,hm,rfl,rfl,h⟩ := q
  let D := verts t
  have sub : D ⊆ W := image_subset_iff.mpr fun _ _ => hm _
  have sz : D.card = n.val+1 := vc hi
  have endpoint {b w : V} (hb : b ∈ W) (r : HasSimplePathIn G D n.val b w) :
      3 ≤ deg G D b := by
    apply le_trans (hd b hb)
    apply card_le_card
    intro j hj
    obtain ⟨jw,bj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_,bj⟩
    by_contra jo
    exact stop j w (hasSimplePathIn_mono (insert_subset jw sub)
      (hasSimplePathIn_cons jo bj.symm r))
  have r : HasSimplePathIn G D n.val (t 0) (t (Fin.last n.val)) :=
    ⟨t,hi,vm t,rfl,rfl,h⟩
  have b₁ := endpoint (hm _) r
  have b₂ := endpoint (hm _) (hasSimplePathIn_symm r)
  obtain ⟨c,hc⟩ := endpoint_cycle r sz (by omega)
  have eq : verts c = D := eq_of_subset_of_card_le hc.sub (by rw [vc hc.inj,sz])
  refine ⟨D,sub,by omega,by omega,cut_zero ?_⟩
  intro b hb w hw bw
  rw [← eq] at hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  let j : Fin (n.val+1) := ⟨(i.val+n.val) % (n.val+1),Nat.mod_lt _ (by omega)⟩
  have path := arc hc i j (Nat.lt_succ_self n.val) rfl
  rw [eq] at path
  exact stop b _ (hasSimplePathIn_mono (insert_subset (mem_sdiff.mp hb).1 sub)
    (hasSimplePathIn_cons (mem_sdiff.mp hb).2 bw path))

/-- Deleting a vertex of degree at most two or an isolated component of
order at most five gives the path bound on arbitrary induced subgraphs. -/
theorem no_p6_edges_le_twice {G : Graph} [DecidableRel G.Adj] {W : VS}
    (hp : ∀ u ∈ W, ∀ v ∈ W, ¬ HasSimplePathIn G W 5 u v) :
    edges G W ≤ 2 * W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    have recBound {D : VS} (h : D ⊆ W) (lt : D.card < W.card) :
        edges G D ≤ 2 * D.card :=
      ih D ⟨h,fun e => lt.not_ge (card_le_card e)⟩ fun u hu v hv q =>
          hp u (h hu) v (h hv) (hasSimplePathIn_mono h q)
    by_cases sm : W.card ≤ 5
    · exact small_twice G sm
    by_cases hd : ∀ x ∈ W, 3 ≤ deg G W x
    · obtain ⟨D,sub,pos,sz,cut⟩ := isolated_path_cycle (card_pos.mp (by omega)) hp hd
      have card := card_sdiff_of_subset sub
      have le := card_le_card sub
      have := recBound (sdiff_subset : W \ D ⊆ W) (by omega)
      have := small_twice G sz
      rw [split_sub G sub,cut]
      omega
    push Not at hd
    obtain ⟨u,hu,lo⟩ := hd
    have := card_erase_of_mem hu
    have := recBound (erase_subset u W) (by omega)
    rw [erase_edges G hu]
    omega

/-! ### Joining disjoint paths across the cut -/

/-- Two paths and the two end edges would give a cycle of length nine. -/
private lemma no_join {l : ℕ} {u v : V} (sp : Sparse G) (dis : Disjoint W T)
    (q : HasSimplePathIn G W k x y) (r : HasSimplePathIn G T l u v)
    (xu : G.Adj x u) (yv : G.Adj y v) (len : k + l = 7) : False := by
  obtain ⟨a,ai,am,rfl,rfl,aa⟩ := q
  obtain ⟨b,bi,bm,rfl,rfl,ba⟩ := hasSimplePathIn_symm r
  let t : Fin 9 → V := fun i =>
    if h : i.val ≤ k then a ⟨i.val,by omega⟩ else b ⟨i.val-(k+1),by omega⟩
  have diff (i j) : a i ≠ b j := fun e => disjoint_left.mp dis (am i) (e.symm ▸ bm j)
  apply sp.no
  apply mkCopyCycle9 t
  · intro i j eq
    dsimp only [t] at eq
    split_ifs at eq
    · have := congrArg Fin.val (ai eq)
      dsimp at this; exact Fin.ext this
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    · have := congrArg Fin.val (bi eq)
      dsimp at this; exact Fin.ext (by omega)
  intro i
  have vs : (i+1).val = (i.val+1) % 9 := rfl
  dsimp only [t]
  split_ifs with h h' h'
  · have e : (i+1).val = i.val + 1 := by omega
    simp only [e]; exact aa ⟨i.val,by omega⟩
  · have e : i.val = k := by omega
    have e' : (i+1).val - (k+1) = 0 := by omega
    simp only [e,e']; exact yv
  · have e : i.val - (k+1) = l := by omega
    have e' : (i+1).val = 0 := by omega
    simp only [e,e']; exact xu.symm
  · have e : (i+1).val - (k+1) = i.val - (k+1) + 1 := by omega
    simp only [e]
    exact ba ⟨i.val-(k+1),by omega⟩

private lemma no_hit_path {l : ℕ} (sp : Sparse G) (c : Cyc G S f)
    (dis : Disjoint W (verts f)) (q : HasSimplePathIn G W k x y)
    (h : Hit l (mask G f x) (mask G f y)) (len : k + l = 7) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := h
  exact no_join sp dis q (dist_path c (by omega) hij) (mm.mp hi) (mm.mp hj) len

private lemma path_two (hx : x ∈ W) (hz : z ∈ W) (hy : y ∈ W)
    (xz : G.Adj x z) (zy : G.Adj z y) (ne : x ≠ y) : HasSimplePathIn G W 2 x y := by
  have r : HasSimplePathIn G {y} 0 y y :=
    ⟨fun _ => y,fun i j _ => Fin.ext (by omega),fun _ => mem_singleton_self _,
      rfl,rfl,fun i => Fin.elim0 i⟩
  exact hasSimplePathIn_mono (insert_subset hx (insert_subset hz (singleton_subset_iff.mpr hy)))
    (hasSimplePathIn_cons (by simp [ne,xz.ne]) xz
      (hasSimplePathIn_cons (by simp [zy.ne]) zy r))

private lemma path_three {w : V} (hx : x ∈ W) (hz : z ∈ W) (hw : w ∈ W) (hy : y ∈ W)
    (xz : G.Adj x z) (zw : G.Adj z w) (wy : G.Adj w y) (ne : x ≠ y) (nw : x ≠ w) (nz : z ≠ y) :
    HasSimplePathIn G W 3 x y := by
  have q := path_two (mem_erase.mpr ⟨xz.ne.symm,hz⟩)
    (mem_erase.mpr ⟨nw.symm,hw⟩) (mem_erase.mpr ⟨ne.symm,hy⟩) zw wy nz
  exact hasSimplePathIn_mono (insert_subset hx (erase_subset _ _))
    (hasSimplePathIn_cons (notMem_erase _ _) xz q)

private lemma same_hit (a : A ⊆ part p) (b : B ⊆ part p)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card) : Hit 4 A B ∧ Hit 6 A B := by
  have s : ∀ i : I, parity (i+4) = parity i := by decide
  obtain ⟨i,hi,hj⟩ : ∃ i ∈ A, i+4 ∈ B := by
    by_contra! h
    have := shift_bound a b (fun i hi => pm.mpr ((s i).trans (pm.mp hi))) h
    rw [pc] at this
    omega
  exact ⟨⟨i,hi,_,hj,.inl rfl⟩,⟨i,hi,_,hj,(by decide : ∀ i : I, Dist 6 i (i+4)) i⟩⟩

private lemma opp_hit (a : A ⊆ part p) (b : B ⊆ part (!p))
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card) : Hit 5 A B := by
  have s : ∀ i : I, parity (i+5) = !parity i := by decide
  obtain ⟨i,hi,hj⟩ : ∃ i ∈ A, i+5 ∈ B := by
    by_contra! h
    have r : A.image (· + 5) ⊆ part (!p) := image_subset_iff.mpr fun i hi =>
      pm.mpr (by rw [s,pm.mp (a hi)])
    have d : Disjoint (A.image (· + 5)) B := by
      rw [Finset.disjoint_left]
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact h i hi
    have u := disjoint_sizes r b d
    rw [pc,card_image_of_injective _ (fun _ _ e => add_right_cancel e)] at u
    omega
  exact ⟨i,hi,_,hj,.inl rfl⟩

/-! ### Counting high vertices and four-masks -/

private def high (G : Graph) [DecidableRel G.Adj] (f : Label) (W : VS) :=
  W.filter fun x => 3 ≤ (mask G f x).card

private def fours (G : Graph) [DecidableRel G.Adj] (f : Label) (W : VS) :=
  W.filter fun x => (mask G f x).card = 4

private def onPart (G : Graph) [DecidableRel G.Adj] (f : Label) (T : VS) (p : Bool) :=
  T.filter fun x => mask G f x ⊆ part p

private lemma high_sub : high G f W ⊆ W := filter_subset _ _

private lemma part_union (h : ∀ x ∈ T, Pure (mask G f x)) :
    onPart G f T false ∪ onPart G f T true = T := by
  apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
  intro x hx
  obtain ⟨p,b⟩ := h x hx
  cases p
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,b⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,b⟩)

private lemma cut_count (sp : Sparse G) (cert : C10CertHyp) (nr : NoReg G)
    (m : MaxTen G S f) :
    let W := S \ verts f
    crossEdges G W (verts f) ≤ 2 * W.card + (high G f W).card + (fours G f W).card := by
  intro W
  have le (u : V) (hu : u ∈ W) : deg G (verts f) u ≤ 2 +
      (if 3 ≤ (mask G f u).card then 1 else 0) +
      (if (mask G f u).card = 4 then 1 else 0) := by
    rw [← mc m.1]
    have := ext_deg_le_4_exceptional sp cert nr m hu
    split_ifs <;> omega
  rw [crossEdges_eq_sum_deg]
  apply (sum_le_sum le).trans
  simp [sum_add_distrib,high,fours,sum_boole,mul_comm]

private lemma same_ind (sp : Sparse G) (c : Cyc G S f) (dis : Disjoint T (verts f))
    (h : ∀ x ∈ T, 3 ≤ (mask G f x).card ∧ mask G f x ⊆ part p) : Ind G T := by
  intro u hu v hv uv
  obtain ⟨a,b⟩ := h u hu
  obtain ⟨l,r⟩ := h v hv
  obtain ⟨i,hi,j,hj,dist⟩ := (same_hit b r a l).2
  exact sp.no (cycle9_of_ext2_path6 (Finset.disjoint_left.mp dis hu)
    (Finset.disjoint_left.mp dis hv) uv (mm.mp hi) (mm.mp hj) (dist_path c (by decide) dist))

private lemma alpha_add (sp : Sparse G) (c : Cyc G S f) (dis : Disjoint T (verts f))
    (ind : Ind G T) (h : ∀ x ∈ T, mask G f x ⊆ part p)
    (a : A ⊆ part (!p)) (ia : Ind (G.comap f) A) : T.card + A.card ≤ 12 := by
  have sub : A.image f ⊆ verts f := image_subset_iff.mpr fun _ _ => vm _ _
  have na (u : V) (hu : u ∈ T) (v : V) (hv : v ∈ A.image f) : ¬ G.Adj u v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact fun e => Finset.disjoint_left.mp (pd p) (h u hu (mm.mpr e)) (a hi)
  have bound := sp.alpha (T ∪ A.image f) (by
    intro u hu v hv
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact ind u hu v hv
    · exact na u hu v hv
    · exact fun e => na v hv u hu e.symm
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact ia _ hi _ hj)
  rw [card_union_of_disjoint (dis.mono_right sub),card_image_of_injective _ c.inj] at bound
  exact bound

private lemma high_partner (sp : Sparse G) (m : MaxTen G S f)
    (hx : x ∈ S \ verts f) (hy : y ∈ S \ verts f) (ne : x ≠ y)
    (sz : (mask G f y).card = 3) : Partner (G.comap f) (mask G f x) (mask G f y) :=
  ⟨sz,admissible sp m hy (Subset.refl _),compatible sp m.1
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 ne (Subset.refl _) (Subset.refl _)⟩

private lemma four_gain (sp : Sparse G) (cert : C10CertHyp) (nr : NoReg G)
    (np4 : NoThreePureFourE G) (m : MaxTen G S f)
    (ex : (fours G f (S \ verts f)).Nonempty) :
    (high G f (S \ verts f)).card + (fours G f (S \ verts f)).card ≤ 9 := by
  let W := S \ verts f
  have ae := exceptional sp cert nr m.1
  obtain ⟨u,hu⟩ := ex
  obtain ⟨uw,sz⟩ := mem_filter.mp hu
  have ad := admissible sp m uw (Subset.refl _)
  by_cases pure : Pure (mask G f u)
  · obtain ⟨p,up⟩ := pure
    obtain ⟨uniq,ind,partners,_⟩ := ae.C _ sz ad p up
    have eq (v : V) (hv : v ∈ fours G f W) : mask G f v = mask G f u :=
      uniq _ (mem_filter.mp hv).2 (admissible sp m (mem_filter.mp hv).1 (Subset.refl _))
    have small : (fours G f W).card < 3 := by
      refine lt_of_le_of_lt (card_le_card ?_) (np4 S f m (nr f (m.1.mono (subset_univ _))))
      intro v hv
      rw [mem_filter]
      exact ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2,p,by rw [eq v hv]; exact up⟩
    have all (v : V) (hv : v ∈ high G f W) :
        3 ≤ (mask G f v).card ∧ mask G f v ⊆ part p := by
      obtain ⟨vw,lo⟩ := mem_filter.mp hv
      refine ⟨lo,?_⟩
      by_cases e : (mask G f v).card = 4
      · rw [eq v (mem_filter.mpr ⟨vw,e⟩)]; exact up
      have := ext_deg_le_4_exceptional sp cert nr m vw
      exact partners _ (high_partner sp m uw vw (by rintro rfl; omega) (by omega))
    have dis : Disjoint (high G f W) (verts f) := Disjoint.mono_left high_sub disjoint_sdiff.symm
    have b := alpha_add sp m.1 dis (same_ind sp m.1 dis all)
      (fun v hv => (all v hv).2) (Subset.refl _) ind
    rw [pc] at b
    change (high G f W).card + (fours G f W).card ≤ 9
    omega
  have one : (high G f W).card ≤ 1 := by
    suffices h : high G f W ⊆ {u} from (card_le_card h).trans (by simp)
    intro v hv
    obtain ⟨vw,lo⟩ := mem_filter.mp hv
    rw [mem_singleton]
    by_contra ne
    obtain ⟨B,b,s⟩ := le_card_iff_exists_subset_card.mp lo
    exact ae.B _ sz ad pure B ⟨s,admissible sp m vw b,
      compatible sp m.1 (mem_sdiff.mp uw).2 (mem_sdiff.mp vw).2 (Ne.symm ne) (Subset.refl _) b⟩
  have sub : fours G f W ⊆ high G f W := fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1,by rw [(mem_filter.mp hv).2]; decide⟩
  have := card_le_card sub
  change (high G f W).card + (fours G f W).card ≤ 9
  omega

private lemma triple_size (sp : Sparse G) (cert : C10CertHyp) (nr : NoReg G)
    (m : MaxTen G S f) (nf : ¬ (fours G f (S \ verts f)).Nonempty)
    (hx : x ∈ high G f (S \ verts f)) : (mask G f x).card = 3 := by
  obtain ⟨h,lo⟩ := mem_filter.mp hx
  have := ext_deg_le_4_exceptional sp cert nr m h
  have ne : (mask G f x).card ≠ 4 := fun e => nf ⟨x,mem_filter.mpr ⟨h,e⟩⟩
  omega

private lemma mixed_D (sp : Sparse G) (cert : C10CertHyp) (nr : NoReg G)
    (m : MaxTen G S f) (nf : ¬ (fours G f (S \ verts f)).Nonempty)
    (hx : x ∈ high G f (S \ verts f)) (mix : ¬ Pure (mask G f x)) :
    let H := high G f (S \ verts f)
    (edges G (verts f) ≤ 15 ∨ H.card ≤ 1) ∧
    ((∃ y ∈ H, Pure (mask G f y)) →
      ∀ u ∈ H, ∀ v ∈ H, Hit 2 (mask G f u) (mask G f v)) := by
  intro H
  have sz := fun {u} (hu : u ∈ H) => triple_size sp cert nr m nf hu
  obtain ⟨lo,hit⟩ := (exceptional sp cert nr m.1).D _ (sz hx)
    (admissible sp m (high_sub hx) (Subset.refl _)) mix
  have partner (y : V) (hy : y ∈ H) (ne : x ≠ y) :=
    high_partner sp m (high_sub hx) (high_sub hy) ne (sz hy)
  constructor
  · by_cases l : edges G (verts f) ≤ 15
    · exact .inl l
    right
    suffices h : H ⊆ {x} from (card_le_card h).trans (by simp)
    intro u hu
    exact mem_singleton.mpr (by
      by_contra ne
      exact lo (by rw [ec m.1]; omega) _ (partner _ hu (Ne.symm ne)))
  rintro ⟨y,hy,py⟩ u hu v hv
  have ne : x ≠ y := by rintro rfl; contradiction
  have any (a : V) (ha : a ∈ H) : mask G f a = mask G f x ∨
      Partner (G.comap f) (mask G f x) (mask G f a) := by
    by_cases e : x = a
    · exact .inl (by rw [e])
    exact .inr (partner _ ha e)
  exact hit ⟨_,partner _ hy ne,py⟩ _ _ (any u hu) (any v hv)

/-! ### Bipartite subgraph of the thirteen-vertex remainder -/

private lemma bip_even {n : ℕ} {t : Fin n → V} (b : Bip G S) (c : Cyc G S t)
    (pos : 0 < n) : n % 2 = 0 := by
  obtain ⟨L,R,_,eq,li,ri⟩ := b
  have flip (i : Fin n) : t (step i) ∈ L ↔ t i ∉ L := by
    have mem (j : Fin n) : t j ∈ L ∨ t j ∈ R := mem_union.mp (eq.symm ▸ c.mem j)
    exact ⟨fun hs hi => li _ hi _ hs (c.adj i), fun hi => (mem _).resolve_right
      (fun hs => ri _ ((mem i).resolve_left hi) _ hs (c.adj i))⟩
  have alt (a : ℕ) (ha : a < n) :
      (t ⟨a,ha⟩ ∈ L ↔ (a % 2 = 0 ↔ t ⟨0,pos⟩ ∈ L)) := by
    induction a with
    | zero => simp
    | succ a ih =>
      have h : a < n := by omega
      have e : (⟨a+1,ha⟩ : Fin n) = step ⟨a,h⟩ := Fin.ext (Nat.mod_eq_of_lt ha).symm
      rw [e,flip,ih h]
      have odd : (a+1) % 2 = 0 ↔ ¬ a % 2 = 0 := by omega
      rw [odd]; tauto
  have last := flip ⟨n-1,by omega⟩
  have fin : step (⟨n-1,by omega⟩ : Fin n) = ⟨0,pos⟩ :=
    Fin.ext (by simp [step,Nat.sub_add_cancel pos])
  rw [fin,alt (n-1)] at last
  by_contra no
  rw [show (n-1)%2 = 0 by omega] at last
  tauto

private lemma bip_small_bound (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp)
    (sp : Sparse G) (nr : NoReg G) (b : Bip G S) (lo : 10 ≤ S.card) (hi : S.card ≤ 13) :
    edges G S ≤ 4 * (S.card - 4) := by
  by_cases ten : HasC G S 10
  · obtain ⟨f,m⟩ := maximal ten
    have a := (exceptional sp cert nr m.1).A
    rw [ec m.1] at a
    have sz := card_sdiff_of_subset m.1.sub
    rw [vc m.1.inj] at sz
    have cut := cut_bound G (fun x hx =>
      (mc m.1 x).symm.trans_le (ext_deg_le_4_exceptional sp cert nr m hx))
    have rest := (b.sub (sdiff_subset : S \ verts f ⊆ S)).bound
    rw [split_sub G m.1.sub]
    rw [sz] at cut rest
    interval_cases h : S.card <;> omega
  by_cases sh : Short G S
  · exact short_bip eg sh b (by omega)
  obtain ⟨n,hn,⟨t,c⟩,first⟩ := shortest sh
  have ev := bip_even b c (by omega)
  have ne : n ≠ 10 := by rintro rfl; exact ten ⟨_,c⟩
  have le := c.le
  have eq : n = 12 := by omega
  subst n
  -- With no ten-cycle the first long cycle has length twelve. Its row
  -- allows 17 edges and there is at most one exterior vertex.
  have core := (row_bound c (by decide) first ch.chord_table_12).1
  have cut := cut_bound G (fun _ hx => long_degree c (by decide) first hx)
  have sz := card_sdiff_of_subset c.sub
  rw [vc c.inj] at sz
  have rest := complete_bound G (S \ verts t)
  have small : (S \ verts t).card - 1 = 0 := by omega
  rw [small,mul_zero] at rest
  have e : edges G S ≤ 17 + 3 * (S.card - 12) := by rw [split_sub G c.sub]; omega
  omega

private def grow (G : Graph) [DecidableRel G.Adj] (W H X Y : VS) : VS :=
  X ∪ ((W \ H).filter fun u => 2 ≤ deg G Y u)

private lemma grow_ind {H X Y : VS} (hw : H ⊆ W) (ys : Y ⊆ H)
    (ix : Ind G X)
    (sep : ∀ w ∈ W, ∀ u ∈ X, ∀ v ∈ Y, G.Adj w u → G.Adj w v → False)
    (nop : ∀ u ∈ Y, ∀ v ∈ Y, ¬ HasSimplePathIn G W 3 u v) :
    Ind G (grow G W H X Y) := by
  let Z := (W \ H).filter fun u => 2 ≤ deg G Y u
  have aux (u : V) (hu : u ∈ Z) : u ∈ W ∧ u ∉ H ∧ 2 ≤ deg G Y u :=
    ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1,(mem_sdiff.mp (mem_filter.mp hu).1).2,
      (mem_filter.mp hu).2⟩
  have diff (u : V) (hu : u ∈ Z) (v : V) (hv : v ∈ X) : ¬ G.Adj u v := by
    obtain ⟨uw,_,d⟩ := aux u hu
    obtain ⟨a,ha,_⟩ := pick d u
    exact fun uv => sep _ uw _ hv _ (mem_filter.mp ha).1 uv (mem_filter.mp ha).2
  intro u hu v hv
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact ix u hu v hv
  · exact fun e => diff v hv u hu e.symm
  · exact diff u hu v hv
  intro uv
  obtain ⟨uw,uo,du⟩ := aux u hu
  obtain ⟨vw,vo,dv⟩ := aux v hv
  obtain ⟨a,ha,_⟩ := pick du u
  obtain ⟨b,hb,ne⟩ := pick dv a
  obtain ⟨ay,ua⟩ := mem_filter.mp ha
  obtain ⟨by',vb⟩ := mem_filter.mp hb
  exact nop a ay b by' (path_three (hw (ys ay)) uw vw (hw (ys by')) ua.symm uv vb
    ne.symm (fun e => vo (e ▸ ys ay)) (fun e => uo (e.symm ▸ ys by')))

/-- Enlarge the two independent sides, then restore the leftover vertices.
Each leftover vertex has at most one neighbour among the original high vertices. -/
private lemma pure_remainder (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp)
    (sp : Sparse G) (nr : NoReg G) (c : Cyc G S f)
    (dis : Disjoint W (verts f)) (sz : W.card = 13)
    (pure : ∀ u ∈ high G f W, Pure (mask G f u)) (many : 10 ≤ (high G f W).card) :
    edges G W ≤ 36 := by
  let H := high G f W
  let X := onPart G f H false
  let Y := onPart G f H true
  have hw : H ⊆ W := high_sub
  have xs : X ⊆ H := filter_subset _ _
  have ys : Y ⊆ H := filter_subset _ _
  have eq : X ∪ Y = H := part_union pure
  have hd : Disjoint H (verts f) := dis.mono_left hw
  have sideFacts (p : Bool) :
      Ind G (onPart G f H p) ∧
      ∀ u ∈ onPart G f H p, ∀ v ∈ onPart G f H p, ¬ HasSimplePathIn G W 3 u v := by
    have facts (u : V) (hu : u ∈ onPart G f H p) :
        3 ≤ (mask G f u).card ∧ mask G f u ⊆ part p :=
      ⟨(mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
    refine ⟨same_ind sp c (hd.mono_left (filter_subset _ _)) facts,?_⟩
    intro u hu v hv q
    obtain ⟨du,pu⟩ := facts u hu
    obtain ⟨dv,pv⟩ := facts v hv
    exact no_hit_path sp c dis q (same_hit pu pv du dv).1 rfl
  have sep (w : V) (hw' : w ∈ W) (u : V) (hu : u ∈ X) (v : V) (hv : v ∈ Y)
      (wu : G.Adj w u) (wv : G.Adj w v) : False := by
    have pu := (mem_filter.mp hu).2
    have pv := (mem_filter.mp hv).2
    have du := (mem_filter.mp (xs hu)).2
    have dv := (mem_filter.mp (ys hv)).2
    have ne : u ≠ v := by
      rintro rfl
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (mask G f u).card by omega)
      exact Finset.disjoint_left.mp (pd false) (pu hi) (pv hi)
    exact no_hit_path sp c dis (path_two (hw (xs hu)) hw' (hw (ys hv)) wu.symm wv ne)
      (opp_hit pu pv du dv) rfl
  let L := grow G W H X Y
  let R := grow G W H Y X
  let D := L ∪ R
  have li : Ind G L := grow_ind hw ys (sideFacts false).1 sep (sideFacts true).2
  have ri : Ind G R := grow_ind hw xs (sideFacts true).1
    (fun w hw' v hv u hu wv wu => sep w hw' u hu v hv wu wv) (sideFacts false).2
  have bip : Bip G D := by
    refine ⟨L,R \ L,disjoint_sdiff,?_,li,fun u hu v hv =>
      ri u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1⟩
    ext u; simp [D]
  have sub : H ⊆ D := by
    rw [← eq]
    exact union_subset_union subset_union_left subset_union_left
  have dw : D ⊆ W := union_subset
    (union_subset (xs.trans hw) ((filter_subset _ _).trans sdiff_subset))
    (union_subset (ys.trans hw) ((filter_subset _ _).trans sdiff_subset))
  have lower : 10 ≤ D.card := many.trans (card_le_card sub)
  have upper : D.card ≤ 13 := (card_le_card dw).trans_eq sz
  have bound := bip_small_bound eg ch cert sp nr bip lower upper
  have small (w : V) (hw' : w ∈ W \ D) : deg G H w ≤ 1 := by
    obtain ⟨ww,wo⟩ := mem_sdiff.mp hw'
    have out : w ∈ W \ H := mem_sdiff.mpr ⟨ww,fun h => wo (sub h)⟩
    have xlo : ¬ 2 ≤ deg G X w :=
      fun h => wo (mem_union_right L (mem_union_right Y (mem_filter.mpr ⟨out,h⟩)))
    have ylo : ¬ 2 ≤ deg G Y w :=
      fun h => wo (mem_union_left R (mem_union_right X (mem_filter.mpr ⟨out,h⟩)))
    by_contra! big
    obtain ⟨u,hu,v,hv,ne⟩ := two big
    obtain ⟨uh,wu⟩ := mem_filter.mp hu
    obtain ⟨vh,wv⟩ := mem_filter.mp hv
    have pair {Z : VS} (uz : u ∈ Z) (vz : v ∈ Z) : 2 ≤ deg G Z w := by
      have h : {u,v} ⊆ Z.filter (G.Adj w) :=
        insert_subset (mem_filter.mpr ⟨uz,wu⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨vz,wv⟩))
      simpa [ne,deg] using card_le_card h
    rw [← eq] at uh vh
    rcases mem_union.mp uh with a|a <;> rcases mem_union.mp vh with b|b
    · exact xlo (pair a b)
    · exact sep w ww u a v b wu wv
    · exact sep w ww v b u a wv wu
    · exact ylo (pair a b)
  have cut := cut_bound G (fun w hw' =>
    (deg_add G sub w).trans (Nat.add_le_add_right (small w hw') _))
  have extra := complete_bound G (W \ D)
  have hc : 10 ≤ H.card := many
  have lim : 1 + (D.card - H.card) ≤ D.card - 9 := by omega
  have e := cut.trans (Nat.mul_le_mul_left _ lim)
  have rest := card_sdiff_of_subset dw
  rw [sz] at rest
  rw [rest] at e extra
  rw [split_sub G dw]
  interval_cases h : D.card <;> omega

/-- Lemma 10.1. The improved remainder bound under the two core exclusions. -/
theorem lemma3_rem23_le_97 {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    (tc : TableCoresHyp G) (nr : NoReg G) (np4 : NoThreePureFourE G)
    {J : VS} (hJ : J.card = 23) :
    edges G J ≤ 97 := by
  by_cases ten : HasC G J 10
  · obtain ⟨f,m⟩ := maximal ten
    let W := J \ verts f
    let H := high G f W
    have sz : W.card = 13 := by
      unfold W; rw [card_sdiff_of_subset m.1.sub,hJ,vc m.1.inj]
    have ew : edges G W ≤ 43 := by
      have t := tc.f_bound W (by omega) (by omega)
      rw [sz] at t
      exact t
    have a := (exceptional sp cert nr m.1).A
    rw [ec m.1] at a
    have split : edges G J = edges G (verts f) + edges G W + crossEdges G W (verts f) :=
      split_sub G m.1.sub
    have cut : crossEdges G W (verts f) ≤ 2 * W.card + H.card + (fours G f W).card :=
      cut_count sp cert nr m
    by_cases ex : (fours G f W).Nonempty
    · have : H.card + (fours G f W).card ≤ 9 := four_gain sp cert nr np4 m ex
      omega
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ex)
    have le : H.card ≤ W.card := card_le_card high_sub
    by_cases pure : ∀ u ∈ H, Pure (mask G f u)
    · by_cases few : H.card ≤ 9
      · omega
      have : edges G W ≤ 36 := pure_remainder eg ch cert sp nr m.1 disjoint_sdiff.symm sz pure
        (show 10 ≤ H.card by omega)
      omega
    push Not at pure
    obtain ⟨x,hx,mix⟩ := pure
    have : edges G (verts f) ≤ 15 ∨ H.card ≤ 1 := (mixed_D sp cert nr m ex hx mix).1
    omega
  exact (tc.no_c10_23 J hJ ten).trans (by decide)

/-! ### Mixed triples and a second ten-cycle -/

/-- From any two opposite-parity positions, distance one or three reaches
every position except, possibly, their two antipodes. -/
private lemma mixed_hit (mix : ¬ Pure A) (big : 3 ≤ B.card) :
    Hit 1 A B ∨ Hit 3 A B := by
  have ex (p : Bool) : ∃ i ∈ A, parity i ≠ p := by
    by_contra! h
    exact mix ⟨p,fun i hi => pm.mpr (h i hi)⟩
  obtain ⟨i,hi,hp⟩ := ex false
  obtain ⟨j,hj,hq⟩ := ex true
  have step' : ∀ i z : I, parity i ≠ parity z → Dist 1 i z ∨ Dist 3 i z ∨ z = i+5 :=
    by decide
  by_contra! no
  have sub : B ⊆ {i+5,j+5} := by
    intro z hz
    have ant (w : I) (hw : w ∈ A) (ne : parity w ≠ parity z) : z = w+5 :=
      ((step' w z ne).resolve_left (fun h => no.1 ⟨_,hw,_,hz,h⟩)).resolve_left
        (fun h => no.2 ⟨_,hw,_,hz,h⟩)
    cases e : parity z
    · exact mem_insert.mpr (.inl (ant i hi (by rw [e];exact hp)))
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (ant j hj (by rw [e];exact hq))))
  have b := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at b
  omega

private lemma no_four_shift (h : ∀ i ∈ A, i+4 ∉ A) : A.card ≤ 4 := by
  have le (p : Bool) : (A ∩ part p).card ≤ 2 := by
    have s : ∀ i : I, parity (i+4) = parity i := by decide
    have b := shift_bound (inter_subset_right : A ∩ part p ⊆ part p)
      (inter_subset_right : A ∩ part p ⊆ part p) (d := 4)
      (fun i hi => pm.mpr ((s i).trans (pm.mp hi)))
      (fun i hi he => h i (mem_inter.mp hi).1 (mem_inter.mp he).1)
    rw [pc] at b
    omega
  have sub : A ⊆ (A ∩ part false) ∪ (A ∩ part true) := by
    intro i hi
    cases e : parity i
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,pm.mpr e⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,pm.mpr e⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := le true
  have := le false
  omega

private lemma mixed_cycle_bound {H : VS} (sp : Sparse G) (c : Cyc G S f)
    (dis : Disjoint W (verts f)) (r : Cyc G W g)
    (mixed : ∀ u ∈ H, ¬ Pure (mask G f u)) (hi : ∀ u ∈ H, 3 ≤ (mask G f u).card) :
    (univ.filter fun i => g i ∈ H).card ≤ 4 := by
  apply no_four_shift
  intro i hi' hj'
  have iu := (mem_filter.mp hi').2
  have jv := (mem_filter.mp hj').2
  have sep := dis.mono_left r.sub
  rcases mixed_hit (mixed _ iu) (hi _ jv) with h|h
  · have path := dist_path r (by decide : 6 < 10)
      ((by decide : ∀ i : I, Dist 6 i (i+4)) i)
    exact no_hit_path sp c sep path h rfl
  · have path := arc r i (i+4) (by decide : 4 < 10) rfl
    exact no_hit_path sp c sep path h rfl

private lemma hit_cycle_bound {H : VS} (sp : Sparse G) (c : Cyc G S f)
    (dis : Disjoint W (verts f)) (r : Cyc G W g)
    (hit : ∀ u ∈ H, ∀ v ∈ H, Hit 2 (mask G f u) (mask G f v)) :
    (univ.filter fun i => g i ∈ H).card ≤ 5 := by
  let K := univ.filter fun i => g i ∈ H
  have h (i : I) (hi : i ∈ K) (hj : i+5 ∈ K) : False :=
    no_hit_path sp c (dis.mono_left r.sub) (arc r i (i+5) (by decide : 5 < 10) rfl)
      (hit _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2) rfl
  have l := shift_bound (subset_univ K) (subset_univ K) (fun i _ => mem_univ _) h
  rw [card_univ,Fintype.card_fin] at l
  change K.card ≤ 5
  omega

private lemma cycle_count {H : VS} (r : Cyc G W g) :
    H.card = (univ.filter fun i => g i ∈ H).card + (H \ verts g).card := by
  have eq : H ∩ verts g = (univ.filter fun i => g i ∈ H).image g := by
    ext u
    simp [verts]
    grind
  rw [← card_image_of_injective _ r.inj,← eq]
  exact (card_inter_add_card_sdiff H (verts g)).symm

/-- With at least eighteen high vertices, a second ten-cycle would have
at least five high positions. Certificate D then forces its entire exterior
to be high and to contain no six-vertex path. -/
private lemma mixed_many (cert : C10CertHyp) (sp : Sparse G) (tc : TableCoresHyp G)
    (nr : NoReg G) (np4 : NoThreePureFourE G) (c : Cyc G S f)
    (dis : Disjoint W (verts f)) (sz : W.card = 23) (many : 18 ≤ (high G f W).card)
    (d : (∃ y ∈ high G f W, Pure (mask G f y)) →
      ∀ u ∈ high G f W, ∀ v ∈ high G f W, Hit 2 (mask G f u) (mask G f v)) :
    edges G W ≤ 91 := by
  by_cases ten : HasC G W 10
  · obtain ⟨g,m⟩ := maximal ten
    let H := high G f W
    let D := W \ verts g
    let K := univ.filter fun i => g i ∈ H
    have sub : H \ verts g ⊆ D := sdiff_subset_sdiff high_sub (Subset.refl _)
    have ds : D.card = 13 := by
      unfold D; rw [card_sdiff_of_subset m.1.sub,sz,vc m.1.inj]
    have eq : H.card = K.card + (H \ verts g).card := cycle_count m.1
    have le := card_le_card sub
    change 18 ≤ H.card at many
    have ex : ∃ y ∈ H, Pure (mask G f y) := by
      by_contra! h
      have : K.card ≤ 4 := mixed_cycle_bound sp c dis m.1 h (fun _ hu => (mem_filter.mp hu).2)
      omega
    have hit := d ex
    have kb : K.card ≤ 5 := hit_cycle_bound sp c dis m.1 hit
    have all : D ⊆ H :=
      (eq_of_subset_of_card_le sub (by omega)) ▸ (sdiff_subset : H \ verts g ⊆ H)
    have rest : edges G D ≤ 2 * D.card := by
      apply no_p6_edges_le_twice
      intro u hu v hv q
      exact no_hit_path sp c (dis.mono_left (sdiff_subset : D ⊆ W)) q
        (hit _ (all hu) _ (all hv)) rfl
    have a := (exceptional sp cert nr m.1).A
    rw [ec m.1] at a
    have bound : crossEdges G D (verts g) ≤
        2 * D.card + (high G g D).card + (fours G g D).card := cut_count sp cert nr m
    have cut : crossEdges G D (verts g) ≤ 39 := by
      by_cases e : (fours G g D).Nonempty
      · have : (high G g D).card + (fours G g D).card ≤ 9 := four_gain sp cert nr np4 m e
        omega
      have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e)
      have : (high G g D).card ≤ D.card := card_le_card high_sub
      omega
    have : edges G W = edges G (verts g) + edges G D + crossEdges G D (verts g) :=
      split_sub G m.1.sub
    omega
  exact tc.no_c10_23 W sz ten

/-! ### Pure triples and Certificate E -/

/-- The opposite class contains an independent pair even without Certificate E. -/
private lemma opp_pair (sp : Sparse G) (c : Cyc G S f) (p : Bool) :
    ∃ A ⊆ part (!p), Ind (G.comap f) A ∧ A.card = 2 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (part (!p)).card by rw [pc]; decide)
  have hj : i+2 ∈ part (!p) :=
    pm.mpr (((by decide : ∀ i : I, parity (i+2) = parity i) i).trans (pm.mp hi))
  have ne := (by decide : ∀ i : I, i ≠ i+2) i
  have na : ¬ (G.comap f).Adj i (i+2) := fun e =>
    noNine sp.no _ (closePath (dist_path c (by decide : 8 < 10)
      ((by decide : ∀ i : I, Dist 8 i (i+2)) i)) e.symm)
  refine ⟨{i,i+2},insert_subset hi (singleton_subset_iff.mpr hj),?_,by simp [ne]⟩
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (G.comap f).loopless.irrefl _
  · exact na
  · exact fun e => na e.symm
  · exact (G.comap f).loopless.irrefl _

private lemma one_side (sp : Sparse G) (c : Cyc G S f) (dis : Disjoint W (verts f))
    (h : ∀ u ∈ high G f W, mask G f u ⊆ part p) : (high G f W).card ≤ 10 := by
  obtain ⟨A,a,ia,sz⟩ := opp_pair sp c p
  have dh : Disjoint (high G f W) (verts f) := dis.mono_left high_sub
  have ind := same_ind sp c dh (fun u hu => ⟨(mem_filter.mp hu).2,h u hu⟩)
  have := alpha_add sp c dh ind h a ia
  omega

private lemma both_sides (sp : Sparse G) (c : Cyc G S f) (dis : Disjoint T (verts f))
    (pure : ∀ u ∈ T, Pure (mask G f u)) (ind : ∀ p, Ind G (onPart G f T p))
    (a : A ⊆ part false) (b : B ⊆ part true)
    (ia : Ind (G.comap f) A) (ib : Ind (G.comap f) B) (sz : 8 ≤ A.card + B.card) :
    T.card ≤ 16 := by
  have x := alpha_add sp c (dis.mono_left (filter_subset _ _)) (ind false)
    (fun _ hu => (mem_filter.mp hu).2) b ib
  have y := alpha_add sp c (dis.mono_left (filter_subset _ _)) (ind true)
    (fun _ hu => (mem_filter.mp hu).2) a ia
  have le := card_union_le (onPart G f T false) (onPart G f T true)
  rw [part_union pure] at le
  unfold onPart at le
  omega

/-- If there is no distance-four pair between the masks, they must overlap.
Otherwise the second would have to be the pair of distance-two neighbours
of *each* position in the first. -/
private lemma pair_overlap (a : A ⊆ part p) (b : B ⊆ part p)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (no : ¬ Hit 6 A B) :
    ∃ j ∈ A, j ∈ B := by
  by_contra! dis
  have eq (i : I) (hi : i ∈ A) : B = {i+2,i+8} := by
    apply eq_of_subset_of_card_le
    · intro j hj
      have par := (pm.mp (a hi)).trans (pm.mp (b hj)).symm
      have ne : i ≠ j := by rintro rfl; exact dis _ hi hj
      have choices : ∀ i j : I, parity i = parity j → i ≠ j →
          Dist 6 i j ∨ j = i+2 ∨ j = i+8 := by decide
      simp only [mem_insert,mem_singleton]
      exact (choices i j par ne).resolve_left fun h => no ⟨_,hi,_,hj,h⟩
    · exact (card_insert_le _ _).trans (by rw [card_singleton];exact hb)
  obtain ⟨i,hi,j,hj,ne⟩ := two ha
  have h₁ : j+2 ∈ ({i+2,i+8} : Mask) := by rw [← eq i hi,eq j hj]; simp
  have h₂ : j+8 ∈ ({i+2,i+8} : Mask) := by rw [← eq i hi,eq j hj]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  have force : ∀ i j : I, (j+2 = i+2 ∨ j+2 = i+8) → (j+8 = i+2 ∨ j+8 = i+8) → i = j :=
    by decide
  exact ne (force _ _ h₁ h₂)

private lemma pure_pair_ind (sp : Sparse G) (m : MaxTen G S f)
    (sub : T ⊆ S \ verts f) (lo : ∀ u ∈ T, 2 ≤ (mask G f u).card)
    (six : ∀ Z : Mask, Z.card = 2 → AdmissibleMask (G.comap f) Z → Pure Z →
      ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → HasSimplePathIn (G.comap f) univ 6 i j)
    (p : Bool) : Ind G (onPart G f T p) := by
  intro u hu v hv uv
  obtain ⟨ut,pu⟩ := mem_filter.mp hu
  obtain ⟨vt,pv⟩ := mem_filter.mp hv
  have close {i j : I} (hi : i ∈ mask G f u) (hj : j ∈ mask G f v)
      (q : HasSimplePathIn G (verts f) 6 (f i) (f j)) : False :=
    sp.no (cycle9_of_ext2_path6 (mem_sdiff.mp (sub ut)).2 (mem_sdiff.mp (sub vt)).2
      uv (mm.mp hi) (mm.mp hj) q)
  by_cases h : Hit 6 (mask G f u) (mask G f v)
  · obtain ⟨i,hi,j,hj,dist⟩ := h
    exact close hi hj (dist_path m.1 (by decide) dist)
  obtain ⟨j,hj,hj'⟩ := pair_overlap pu pv (lo _ ut) (lo _ vt) h
  obtain ⟨i,hi,ne⟩ := pick (lo _ ut) j
  have a : {i,j} ⊆ mask G f u := insert_subset hi (singleton_subset_iff.mpr hj)
  have q := six {i,j} (by simp [ne]) (admissible sp m (sub ut) a)
    ⟨p,a.trans pu⟩ i (by simp) j (by simp) ne
  exact close hi hj' (path_map f m.1.inj (fun _ _ => vm _ _) (fun _ _ e => e) q)

private noncomputable def pureLarge (G : Graph) [DecidableRel G.Adj] (f : Label) (W : VS) :=
  W.filter fun u => 2 ≤ (mask G f u).card ∧ Pure (mask G f u)

private noncomputable def mixedTwo (G : Graph) [DecidableRel G.Adj] (f : Label) (W : VS) :=
  W.filter fun u => (mask G f u).card = 2 ∧ ¬ Pure (mask G f u)

private lemma refined_cut (c : Cyc G S f) (pure : ∀ u ∈ high G f W, Pure (mask G f u))
    (tr : ∀ u ∈ high G f W, (mask G f u).card = 3) :
    crossEdges G W (verts f) ≤ W.card + (pureLarge G f W).card +
      (high G f W).card + (mixedTwo G f W).card := by
  have le (u : V) (hu : u ∈ W) : deg G (verts f) u ≤ 1 +
      (if 2 ≤ (mask G f u).card ∧ Pure (mask G f u) then 1 else 0) +
      (if 3 ≤ (mask G f u).card then 1 else 0) +
      (if (mask G f u).card = 2 ∧ ¬ Pure (mask G f u) then 1 else 0) := by
    rw [← mc c]
    by_cases h : 3 ≤ (mask G f u).card
    · have hh : u ∈ high G f W := mem_filter.mpr ⟨hu,h⟩
      simp [tr _ hh,pure _ hh]
    by_cases b : (mask G f u).card = 2
    · by_cases p : Pure (mask G f u) <;> simp [b,p]
    have small : (mask G f u).card ≤ 1 := by omega
    exact small.trans (by omega)
  rw [crossEdges_eq_sum_deg]
  apply (sum_le_sum le).trans
  simp [sum_add_distrib,pureLarge,high,mixedTwo,sum_boole]

private lemma antipodal_many {M : VS} (sp : Sparse G) (tc : TableCoresHyp G)
    (c : Cyc G S f) (dis : Disjoint W (verts f)) (sz : W.card = 23)
    (sub : M ⊆ W) (many : 7 ≤ M.card)
    (hit : ∀ u ∈ M, ∀ v ∈ M, Hit 5 (mask G f u) (mask G f v)) :
    edges G W ≤ 79 := by
  have one (z : V) (hz : z ∈ W) : deg G M z ≤ 1 := by
    by_contra! big
    obtain ⟨u,hu,v,hv,ne⟩ := two big
    obtain ⟨um,zu⟩ := mem_filter.mp hu
    obtain ⟨vm,zv⟩ := mem_filter.mp hv
    exact no_hit_path sp c dis (path_two (sub um) hz (sub vm) zu.symm zv ne)
      (hit _ um _ vm) rfl
  have cut := cut_bound G (fun _ h => one _ (mem_sdiff.mp h).1 : ∀ z ∈ W \ M, deg G M z ≤ 1)
  have inside : 2 * edges G M ≤ M.card * 1 := by
    rw [double]
    exact cut_bound G (fun z hz => one z (sub hz))
  have card := card_sdiff_of_subset sub
  have lim := card_le_card sub
  have rest : edges G (W \ M) ≤ 60 := by
    by_cases h : 11 ≤ (W \ M).card
    · have hi : (W \ M).card ≤ 16 := by omega
      apply (tc.f_bound _ h (by omega)).trans
      interval_cases e : (W \ M).card <;> decide
    have le := Nat.mul_le_mul (show (W \ M).card ≤ 10 by omega)
      (show (W \ M).card - 1 ≤ 9 by omega)
    have := (complete_bound G (W \ M)).trans le
    omega
  rw [split_sub G sub]
  omega

private lemma two_side_close (cert : C10CertHyp) (sp : Sparse G) (tc : TableCoresHyp G)
    (nr : NoReg G) (m : MaxTen G S f) (sz : (S \ verts f).card = 23)
    (rest : edges G (S \ verts f) ≤ 97)
    (pure : ∀ u ∈ high G f (S \ verts f), Pure (mask G f u))
    (nf : ¬ (fours G f (S \ verts f)).Nonempty)
    (both : ∀ p, ∃ u ∈ high G f (S \ verts f), mask G f u ⊆ part p) :
    edges G S ≤ 175 := by
  let W := S \ verts f
  let H := high G f W
  let P := pureLarge G f W
  let M := mixedTwo G f W
  change W.card = 23 at sz
  change edges G W ≤ 97 at rest
  have dis : Disjoint W (verts f) := disjoint_sdiff.symm
  have tr (u : V) (hu : u ∈ H) := triple_size sp cert nr m nf hu
  have ae := exceptional sp cert nr m.1
  have a := ae.A
  rw [ec m.1] at a
  obtain ⟨l,hl,pl⟩ := both false
  obtain ⟨r,hr,pr⟩ := both true
  obtain ⟨⟨A,pa,B,pb,ia,ib,ab⟩,pairs⟩ := ae.E _ _ (tr _ hl) (tr _ hr)
    (admissible sp m (high_sub hl) (Subset.refl _))
    (admissible sp m (high_sub hr) (Subset.refl _)) pl pr
  have dh : Disjoint H (verts f) := dis.mono_left high_sub
  have ih (p : Bool) : Ind G (onPart G f H p) :=
    same_ind sp m.1 (dh.mono_left (filter_subset _ _)) (p := p)
      (fun _ hu => ⟨(mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩)
  have t : H.card ≤ 16 := both_sides sp m.1 dh pure ih pa pb ia ib ab
  have split : edges G S = edges G (verts f) + edges G W + crossEdges G W (verts f) :=
    split_sub G m.1.sub
  have rough : crossEdges G W (verts f) ≤ W.card * 3 := by
    apply cut_bound
    intro u hu
    rw [← mc m.1]
    by_cases h : 3 ≤ (mask G f u).card
    · exact (tr u (mem_filter.mpr ⟨hu,h⟩)).le
    omega
  by_cases k : 17 ≤ edges G (verts f)
  · have cert2 := pairs (by rw [ec m.1]; exact k)
    have ps : P ⊆ W := filter_subset _ _
    have ip : ∀ p, Ind G (onPart G f P p) :=
      pure_pair_ind sp m ps (fun u hu => (mem_filter.mp hu).2.1)
        (fun Z hZ ad => (cert2 Z hZ ad).1)
    have plim : P.card ≤ 16 := both_sides sp m.1 (dis.mono_left ps)
      (fun _ hu => (mem_filter.mp hu).2.2) ip pa pb ia ib ab
    have cut : crossEdges G W (verts f) ≤ W.card + P.card + H.card + M.card :=
      refined_cut m.1 pure tr
    by_cases ex : M.Nonempty
    · obtain ⟨u,hu⟩ := ex
      have ad (v : V) (hv : v ∈ M) : AdmissibleMask (G.comap f) (mask G f v) :=
        admissible sp m (mem_filter.mp hv).1 (Subset.refl _)
      obtain ⟨eq,dist,uniq⟩ := (cert2 _ (mem_filter.mp hu).2.1 (ad u hu)).2
        (mem_filter.mp hu).2.2
      rw [ec m.1] at eq
      by_cases few : M.card ≤ 6
      · omega
      have same (v : V) (hv : v ∈ M) : mask G f v = mask G f u :=
        uniq _ (mem_filter.mp hv).2.1 (ad v hv) (mem_filter.mp hv).2.2
      have hit (v : V) (hv : v ∈ M) (w : V) (hw : w ∈ M) : Hit 5 (mask G f v) (mask G f w) := by
        rw [same v hv,same w hw]
        obtain ⟨i,hi,j,hj,ne⟩ := two (mem_filter.mp hu).2.1.ge
        exact ⟨i,hi,j,hj,dist _ hi _ hj ne⟩
      have := antipodal_many sp tc m.1 dis sz (filter_subset _ _) (by omega : 7 ≤ M.card) hit
      omega
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ex)
    omega
  have no : (fours G f W).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp nf)
  have cut : crossEdges G W (verts f) ≤ 2 * W.card + H.card + (fours G f W).card :=
    cut_count sp cert nr m
  omega

/-! ### Global closure -/

/-- Closure of the exceptional ten-cycle cases of Theorem 11.1. -/
theorem exceptional_c10_le_175 {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    (tc : TableCoresHyp G) (nr : NoReg G) (np4 : NoThreePureFourE G)
    (h10 : HasC G univ 10) :
    G.edgeFinset.card ≤ 175 := by
  obtain ⟨f,m⟩ := maximal h10
  let W := univ \ verts f
  let H := high G f W
  have sz : W.card = 23 := by
    unfold W
    rw [card_sdiff_of_subset m.1.sub,vc m.1.inj,card_univ,Fintype.card_fin]
  have dis : Disjoint W (verts f) := disjoint_sdiff.symm
  have a := (exceptional sp cert nr m.1).A
  rw [ec m.1] at a
  have rest := lemma3_rem23_le_97 eg ch cert sp tc nr np4 sz
  have split : edges G univ = edges G (verts f) + edges G W + crossEdges G W (verts f) :=
    split_sub G m.1.sub
  have cut : crossEdges G W (verts f) ≤ 2 * W.card + H.card + (fours G f W).card :=
    cut_count sp cert nr m
  rw [← on_all G]
  -- Four-masks.
  by_cases ex : (fours G f W).Nonempty
  · have : H.card + (fours G f W).card ≤ 9 := four_gain sp cert nr np4 m ex
    omega
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ex)
  -- Mixed triples.
  by_cases mx : ∃ u ∈ H, ¬ Pure (mask G f u)
  · obtain ⟨u,hu,mix⟩ := mx
    obtain ⟨l,hit⟩ := mixed_D sp cert nr m ex hu mix
    change edges G (verts f) ≤ 15 ∨ H.card ≤ 1 at l
    by_cases few : H.card ≤ 17
    · omega
    have bound : edges G W ≤ 91 := mixed_many cert sp tc nr np4 m.1 dis sz
      (show 18 ≤ H.card by omega) hit
    have : H.card ≤ W.card := card_le_card high_sub
    omega
  -- Pure triples on one or both sides.
  push Not at mx
  by_cases both : ∀ p, ∃ u ∈ H, mask G f u ⊆ part p
  · exact two_side_close cert sp tc nr m sz rest mx ex both
  push Not at both
  obtain ⟨p,none⟩ := both
  have one (u : V) (hu : u ∈ H) : mask G f u ⊆ part (!p) := by
    obtain ⟨q,hq⟩ := mx _ hu
    have ne : q ≠ p := by rintro rfl; exact none u hu hq
    have e : q = !p := (by decide : ∀ a b : Bool, a ≠ b → a = !b) q p ne
    rw [← e]; exact hq
  have : H.card ≤ 10 := one_side sp m.1 dis one
  omega

private lemma long_min {n : ℕ} (sp : Sparse G) (no : ¬ HasC G univ 10)
    (h : 9 ≤ n) (c : HasC G S n) : 11 ≤ n := by
  have n9 : n ≠ 9 := by rintro rfl; exact noNine sp.no _ c
  have n10 : n ≠ 10 := by
    rintro rfl
    obtain ⟨_,cy⟩ := c
    exact no ⟨_,cy.mono (subset_univ _)⟩
  omega

/-- After the second deletion at most eleven vertices remain. -/
private lemma without_ten (eg : EGHyp) (ch : ChordCertHyp) (sp : Sparse G)
    (tc : TableCoresHyp G) (no : ¬ HasC G univ 10) : G.edgeFinset.card ≤ 175 := by
  have last (T : VS) (ht : T.card ≤ 11) : edges G T ≤ 36 := by
    by_cases e : T.card = 11
    · have h := tc.f_bound T (by omega) (by omega)
      rw [e] at h
      exact h.trans (by decide)
    have sh : Short G T := by
      intro n hn c
      have := long_min sp no hn c
      obtain ⟨_,cy⟩ := c
      have := cy.le
      omega
    have := short_bound eg sh
    omega
  have mid (W : VS) (hw : W.card ≤ 22) : edges G W ≤ 86 := by
    by_cases sh : Short G W
    · have := short_bound eg sh
      omega
    obtain ⟨n,hn,⟨g,c⟩,first⟩ := shortest sh
    have l := long_min sp no hn (S := W) ⟨g,c⟩
    have cut := (remove_long ch c l first).1
    have sz := card_sdiff_of_subset c.sub
    rw [vc c.inj] at sz
    have := c.le
    have := last (W \ verts g) (by omega)
    omega
  rw [← on_all G]
  have size : (univ : VS).card = 33 := by simp
  by_cases sh : Short G univ
  · have := short_bound eg sh
    omega
  obtain ⟨n,hn,⟨f,c⟩,first⟩ := shortest sh
  have l := long_min sp no hn (S := univ) ⟨f,c⟩
  have cut := (remove_long ch c l first).1
  have sz := card_sdiff_of_subset c.sub
  rw [vc c.inj] at sz
  have := c.le
  have := mid (univ \ verts f) (by omega)
  omega

/-- Sparse branch B, conditional on the circumference and finite certificates
and the table and core closures of Sections 8 and 9. -/
theorem sparse_branchB_of_hyps {G : Graph} [DecidableRel G.Adj]
    (eg : EGHyp) (ch : ChordCertHyp) (cert : C10CertHyp) (sp : Sparse G)
    (tc : TableCoresHyp G) :
    G.edgeFinset.card ≤ 175 := by
  by_cases ten : HasC G univ 10
  · by_cases nr : NoReg G
    · by_cases np4 : NoThreePureFourE G
      · exact exceptional_c10_le_175 eg ch cert sp tc nr np4 ten
      exact tc.pure4_close np4
    unfold NoReg at nr
    push Not at nr
    exact tc.reg_close nr
  exact without_ten eg ch sp tc ten


end R3C9BranchB
