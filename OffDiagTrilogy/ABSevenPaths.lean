module

public import OffDiagTrilogy.ABLarge

@[expose] public section

open SimpleGraph Finset UniformBridge UniformBridge.HallPaths C11Stability.CorePath
open scoped Classical

namespace OffDiagOdd.Bridge.Seven

variable {V : Type} {R : SimpleGraph V} {C D E A H U : Finset V}
  {x y u v a b c : V} {d t : ℕ}

/-- A representative in each of three slots. The first slot can be a singleton. -/
lemma reps (ha : 1 ≤ C.card) (hb : 2 ≤ D.card) (hc : 2 ≤ E.card)
    (wide : 3 ≤ (D ∪ E).card) :
    ∃ a ∈ C, ∃ b ∈ D, ∃ c ∈ E, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ac⟩ := card_pos.mp ha
  obtain ⟨b,bd,ba⟩ := pickOne hb a
  obtain ⟨c,ce,ca⟩ := pickOne hc a
  by_cases bc : b = c
  · subst c
    obtain ⟨z,hz,za,zb⟩ := pickTwo wide a b
    rcases mem_union.mp hz with h | h
    · exact ⟨a,ac,z,h,b,ce,za.symm,ba.symm,zb⟩
    · exact ⟨a,ac,b,bd,z,h,ba.symm,za.symm,zb.symm⟩
  exact ⟨a,ac,b,bd,c,ce,ba.symm,ca.symm,bc⟩

lemma four (ds : Disjoint A U) (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U)
    (xy : x ≠ y) (xu : x ≠ u) (uy : u ≠ y)
    (left : 1 ≤ (slot R A x u).card) (right : 2 ≤ (slot R A u y).card) :
    Segment R (A ∪ U) 5 x y := by
  obtain ⟨a,ha⟩ := card_pos.mp left
  obtain ⟨b,hb,ba⟩ := pickOne right a
  obtain ⟨aa,xa,ua⟩ := mem_slot ha
  obtain ⟨ab,ub,yb⟩ := mem_slot hb
  have p := link_two (A := ({b} : Finset V)) (U := {u,y}) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) uy (mem_singleton_self _) ub yb
  have q := (p.prepend (by simp [ba.symm,apart ds aa hu,apart ds aa hy]) ua.symm).prepend
    (by simp [xu,xy,xa.ne,apart ds.symm hx ab]) xa
  exact q.mono (by simp [insert_subset_iff,aa,ab,hx,hu,hy])

lemma six (ds : Disjoint A U) (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U) (hv : v ∈ U)
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v) (uy : u ≠ y) (vy : v ≠ y) (uv : u ≠ v)
    (ha : a ∈ slot R A x u) (hb : b ∈ slot R A u v) (hc : c ∈ slot R A v y)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Segment R (A ∪ U) 7 x y := by
  obtain ⟨ma,xa,ua⟩ := mem_slot ha
  obtain ⟨mb,ub,vb⟩ := mem_slot hb
  obtain ⟨mc,vc,yc⟩ := mem_slot hc
  have p := link_two (A := ({c} : Finset V)) (U := {v,y}) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) vy (mem_singleton_self _) vc yc
  have q := (p.prepend (by simp [bc,vb.ne.symm,apart ds mb hy]) vb.symm).prepend
    (by simp [uv,uy,ub.ne,apart ds.symm hu mc]) ub
  have r := (q.prepend (by simp [ab,ac,ua.ne.symm,apart ds ma hv,apart ds ma hy]) ua.symm).prepend
    (by simp [xu,xv,xy,xa.ne,apart ds.symm hx mb,apart ds.symm hx mc]) xa
  exact r.mono (by simp [insert_subset_iff,ma,mb,mc,hx,hu,hv,hy])

lemma helpers (n : 4 ≤ H.card) (x y : V) :
    ∃ u ∈ H, ∃ v ∈ H, x ≠ u ∧ x ≠ v ∧ u ≠ y ∧ v ≠ y ∧ u ≠ v := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (H \ {x,y}).card by
    have := le_card_sdiff ({x,y} : Finset V) H
    have e := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at e
    omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hu hv
  exact ⟨u,hu.1,v,hv.1,Ne.symm hu.2.1,Ne.symm hv.2.1,hu.2.2,hv.2.2,uv⟩

/-- Both endpoints can miss one more column than a helper if the middle
slot contains at least three choices. -/
lemma wide_paths (ds : Disjoint A U) (sub : H ⊆ U) (n : 4 ≤ H.card)
    (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y)
    (left : ∀ u ∈ H, 2 ≤ (slot R A x u).card)
    (right : ∀ v ∈ H, 2 ≤ (slot R A v y).card)
    (mid : ∀ u ∈ H, ∀ v ∈ H, 3 ≤ (slot R A u v).card) :
    Segment R (A ∪ U) 5 x y ∧ Segment R (A ∪ U) 7 x y := by
  obtain ⟨u,hu,v,hv,xu,xv,uy,vy,uv⟩ := helpers n x y
  obtain ⟨a,ha,c,hc,ac⟩ := exists_two_distinct (left u hu) (right v hv)
  obtain ⟨b,hb,ba,bc⟩ := pickTwo (mid u hu v hv) a c
  exact ⟨four ds hx hy (sub hu) xy xu uy (le_trans (by decide) (left u hu)) (right u hu),
    six ds hx hy (sub hu) (sub hv) xy xu xv uy vy uv ha hb hc ba.symm ac bc⟩

/-- With three good rows (two helpers and the last endpoint), swap the
helpers to give their two slots at least three columns in total. -/
lemma narrow_paths (ds : Disjoint A U) (sub : H ⊆ U) (n : 4 ≤ H.card)
    (hd : 1 ≤ d) (na : 2*d+2 ≤ A.card) (good : ∀ z ∈ H, (miss R A z).card ≤ d)
    (hx : x ∈ U) (hy : y ∈ H) (xy : x ≠ y) (light : (miss R A x).card ≤ d+1) :
    Segment R (A ∪ U) 5 x y ∧ Segment R (A ∪ U) 7 x y := by
  obtain ⟨u,hu,v,hv,xu,xv,uy,vy,uv⟩ := helpers n x y
  have left (w) (hw : w ∈ H) : 1 ≤ (slot R A x w).card := by
    have := slot_bound R A x w
    have := good w hw
    omega
  have both (z) (hz : z ∈ H) (w) (hw : w ∈ H) : 2 ≤ (slot R A z w).card := by
    have := slot_bound R A z w
    have := good w hw
    have := good z hz
    omega
  refine ⟨four ds hx (sub hy) (sub hu) xy xu uy (left u hu) (both u hu y hy),?_⟩
  have go {i j : V} (hi : i ∈ H) (hj : j ∈ H) (xi : x ≠ i) (xj : x ≠ j)
      (iy : i ≠ y) (jy : j ≠ y) (ij : i ≠ j)
      (wide : 3 ≤ (slot R A y j ∪ slot R A j i).card) : Segment R (A ∪ U) 7 x y := by
    have w : 3 ≤ (slot R A i j ∪ slot R A j y).card := by
      unfold slot at wide ⊢
      rwa [union_comm,union_comm (miss R A i),union_comm (miss R A j) (miss R A y)]
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := reps (left i hi) (both i hi j hj) (both j hj y hy) w
    exact six ds hx (sub hy) (sub hi) (sub hj) xy xi xj iy jy ij ha hb hc ab ac bc
  rcases three_helpers (k := 3) hd (by omega) y u v (good y hy) (good u hu) (good v hv) with h|h
  · exact go hv hu xv xu vy uy uv.symm h
  · exact go hu hv xu xv uy vy uv h

end OffDiagOdd.Bridge.Seven
