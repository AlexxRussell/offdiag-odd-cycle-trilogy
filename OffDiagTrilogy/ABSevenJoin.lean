module

public import OffDiagTrilogy.ABSevenPaths

@[expose] public section

open SimpleGraph Finset UniformBridge UniformBridge.HallPaths C11Stability.CorePath
open scoped Classical

namespace OffDiagOdd.Bridge.Seven

variable {V : Type} {R : SimpleGraph V} {C D H F S L M U : Finset V}
  {x y z : V} {d e t m : ℕ}

lemma no_edge (no : ¬ cycleGraph (2*t+1) ⊑ R) (len : t = 2 ∨ t = 3)
    (paths : Segment R U 5 x y ∧ Segment R U 7 x y) (adj : R.Adj x y) : False := by
  rcases len with h|h <;> subst t
  · exact no (paths.1.close (by decide) adj.symm)
  · exact no (paths.2.close (by decide) adj.symm)

/-- The rows in H can serve as helpers on the column set C. All but at
most six rows lie in L and can serve as the first endpoint. -/
structure Band (R : SimpleGraph V) (S C H L : Finset V) (d : ℕ) : Prop where
  ds : Disjoint C S
  hs : H ⊆ S
  ls : L ⊆ S
  many : S.card ≤ L.card + 6
  width : 2*d+2 ≤ C.card
  pos : 1 ≤ d
  good : ∀ x ∈ H, (miss R C x).card ≤ d
  light : ∀ x ∈ L, (miss R C x).card ≤ d+1
  full : 6 ≤ C.card → 4 ≤ H.card

lemma Band.ind (a : Band R S C H L d) (no : ¬ cycleGraph (2*t+1) ⊑ R)
    (len : t = 2 ∨ t = 3) (n : 4 ≤ H.card) : IsIndep R H := by
  intro x hx y hy adj
  exact no_edge no len (narrow_paths a.ds a.hs n a.pos a.width a.good (a.hs hx) hy adj.ne
    (Nat.le_succ_of_le (a.good _ hx))) adj

/-- A joint light row z joins good endpoints on opposite sides. The path
on C is supported on the helper set and z, so y is free for the closure. -/
lemma Band.cross (a : Band R S C H L d) (b : Band R S D F M e)
    (no : ¬ cycleGraph (2*t+1) ⊑ R) (len : t = 2 ∨ t = 3)
    (cd : Disjoint C D) (n : 4 ≤ H.card) (hx : x ∈ H) (hy : y ∈ F)
    (zl : (miss R C z).card ≤ d+1) (zm : z ∈ M) (zx : z ≠ x) (zy : z ≠ y) (adj : R.Adj x y) : False := by
  by_cases yh : y ∈ H
  · exact a.ind no len n x hx y yh adj
  have sub : insert z H ⊆ S := insert_subset (b.ls zm) a.hs
  have p := narrow_paths (a.ds.mono_right sub) (subset_insert _ _) n a.pos a.width a.good
    (mem_insert_self z H) hx zx zl
  have col : 1 ≤ (slot R D y z).card := by
    have := slot_bound R D y z
    have := b.good y hy
    have := b.light z zm
    have := b.width
    omega
  obtain ⟨w,hw⟩ := card_pos.mp col
  obtain ⟨wd,yw,zw⟩ := mem_slot hw
  have oy : y ∉ C ∪ insert z H := by
    simp [disjoint_right.mp a.ds (b.hs hy),zy.symm,yh]
  have ow := disjoint_right.mp (disjoint_union_left.mpr
    ⟨cd,(b.ds.mono_right sub).symm⟩) wd
  rcases len with h|h <;> subst t
  · have q : HasSimplePathIn R (C ∪ insert z H) 2 z x := by
      have size : 1 ≤ (slot R C z x).card := by
        have := slot_bound R C z x
        have := zl
        have := a.good x hx
        have := a.width
        omega
      obtain ⟨v,hv⟩ := card_pos.mp size
      obtain ⟨vc,zv,xv⟩ := mem_slot hv
      exact link_two (mem_insert_self _ _) (mem_insert_of_mem hx) zx vc zv xv
    exact no (close_ext2_path (k := 2) (by decide) q oy ow adj yw zw.symm)
  · exact no (close_ext2_path (k := 3) (by decide) p.1 oy ow adj yw zw.symm)

/-- Three good rows on five columns suffice when the fourth helper can be
taken from L. The two good rows in the last slot share three columns. -/
lemma Band.triple (a : Band R S C H L d) (no : ¬ cycleGraph (2*t+1) ⊑ R)
    (len : t = 2 ∨ t = 3) (ns : 13 ≤ S.card) (nc : 5 ≤ C.card)
    (nh : H.card = 3) : IsIndep R H := by
  have := a.pos
  have := a.width
  have := a.full
  have := a.many
  have hd : d = 1 := by omega
  intro x hx y hy adj
  obtain ⟨u,hu,ux,uy⟩ := pickTwo (T := H) (by omega) x y
  obtain ⟨v,hv,vh⟩ := pickOutside (show H.card < L.card by omega)
  have xv : x ≠ v := fun e => vh (e ▸ hx)
  have yv : y ≠ v := fun e => vh (e ▸ hy)
  have uv : u ≠ v := fun e => vh (e ▸ hu)
  have two (w) (hw : w ∈ H) : 2 ≤ (slot R C v w).card := by
    have := slot_bound R C v w
    have := a.light v hv
    have := a.good w hw
    omega
  have l : 2 ≤ (slot R C x v).card := by
    unfold slot
    rw [union_comm]
    exact two x hx
  have r : 3 ≤ (slot R C u y).card := by
    have := slot_bound R C u y
    have := a.good u hu
    have := a.good y hy
    omega
  obtain ⟨i,hi,j,hj,ij⟩ := exists_two_distinct l (two u hu)
  obtain ⟨k,hk,ki,kj⟩ := pickTwo r i j
  exact no_edge no len
    ⟨four a.ds (a.hs hx) (a.hs hy) (a.ls hv) adj.ne xv yv.symm (by omega) (two y hy),
     six a.ds (a.hs hx) (a.hs hy) (a.ls hv) (a.hs hu) adj.ne xv ux.symm yv.symm uy
       uv.symm hi hj hk ij ki.symm kj.symm⟩ adj

/-- Orient towards the larger helper set. When the other set has fewer
than four rows, a single additional independent vertex usually suffices. -/
lemma ordered (a : Band R S C H L d) (b : Band R S D F M e)
    (no : ¬ cycleGraph (2*t+1) ⊑ R) (len : t = 2 ∨ t = 3)
    (bound : AlphaBound R m) (cd : Disjoint C D) (cover : S ⊆ H ∪ F)
    (order : F.card ≤ H.card) (ns : 13 ≤ S.card) (big : m < S.card)
    (gap : m+2 ≤ S.card ∨ 6 ≤ D.card) (room : m+3 ≤ S.card ∨ 5 ≤ D.card) : False := by
  have total := (card_le_card cover).trans (card_union_le _ _)
  have nh : 4 ≤ H.card := by omega
  have ih := a.ind no len nh
  have cross (x) (hx : x ∈ H) (y) (hy : y ∈ F) (adj : R.Adj x y) : False := by
    by_cases yh : y ∈ H
    · exact ih x hx y yh adj
    have := b.many
    by_cases nf : 4 ≤ F.card
    · have := a.many
      have := overlap a.ls b.ls
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (L ∩ M).card by omega)
      obtain ⟨zl,zm⟩ := mem_inter.mp hz
      by_cases zx : z = x
      · subst z
        exact no_edge no len (narrow_paths b.ds b.hs nf b.pos b.width b.good
          (a.hs hx) hy adj.ne (b.light _ zm)) adj
      by_cases zy : z = y
      · subst z
        exact no_edge no len (narrow_paths a.ds a.hs nh a.pos a.width a.good
          (b.hs hy) hx adj.ne.symm (a.light _ zl)) adj.symm
      exact a.cross b no len cd nh hx hy (a.light z zl) zm zx zy adj
    have := overlap a.hs b.ls
    obtain ⟨z,hz,zx⟩ := pickOne (T := H ∩ M) (by omega) x
    obtain ⟨zh,zm⟩ := mem_inter.mp hz
    have zy : z ≠ y := fun e => yh (e ▸ zh)
    exact a.cross b no len cd nh hx hy (Nat.le_succ_of_le (a.good _ zh)) zm zx zy adj
  by_cases ind : IsIndep R F
  · exact big.not_ge ((card_le_card cover).trans (bound _ (indep_union ih ind cross)))
  have := b.full
  have nf : ¬ 4 ≤ F.card := fun n => ind (b.ind no len n)
  have small : F.card ≤ 2 ∨ m+3 ≤ S.card := by
    by_cases h : F.card = 3 ∧ 5 ≤ D.card
    · exact (ind (b.triple no len ns h.2 h.1)).elim
    omega
  have hmax := bound _ ih
  obtain ⟨y,hy,yh⟩ := pickOutside (show H.card < S.card by omega)
  have yf := (mem_union.mp (cover hy)).resolve_left yh
  have single : IsIndep R {y} := by
    intro u hu v hv ad
    rw [mem_singleton] at hu hv
    exact ad.ne (hu.trans hv.symm)
  have h := bound _ (indep_union ih single (fun x hx v hv => mem_singleton.mp hv ▸ cross x hx y yf))
  rw [union_singleton,card_insert_of_notMem yh] at h
  omega

end OffDiagOdd.Bridge.Seven
