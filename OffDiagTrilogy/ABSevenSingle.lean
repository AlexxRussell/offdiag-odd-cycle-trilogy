module

public import OffDiagTrilogy.ABSevenBalanced
public import OffDiagTrilogy.ABSevenTight

@[expose] public section

open SimpleGraph Finset UniformBridge UniformBridge.HallPaths C11Stability.CorePath
open scoped Classical

namespace OffDiagOdd.Bridge.Seven

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U Y : Finset V} {m t l : ℕ}

lemma miss_degree (R : SimpleGraph V) (A : Finset V) (x : V) :
    (A.filter (R.Adj x)).card + (miss R A x).card = A.card :=
  card_filter_add_card_filter_not (s := A) (R.Adj x)

lemma good_sub (B G : SimpleGraph V) (A J : Finset V) :
    goodSet B G A J ⊆ J \ heavy B A J := by
  intro x hx
  obtain ⟨hj,g⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hj,fun bad => ?_⟩
  have := g.light
  have h : 2 ≤ (A.filter (B.Adj x)).card := (mem_filter.mp bad).2
  omega

/-- In a full clique every exterior row has at most one green neighbor.
With only five columns retained, use four designated helpers. -/
lemma first_pool (p : Position R B G m t l P Q J A) (np : P.card = 6)
    (enough : A = P ∨ 4 ≤ (goodSet B G A J).card) :
    Pool R A (J \ heavy B A J) t := by
  let W := J \ heavy B A J
  have f := p.f
  have aj := f.pj.mono_left p.sub
  have aw : Disjoint A W := aj.mono_right sdiff_subset
  have na : 5 ≤ A.card := by have := p.sizes; omega
  have green (x) (hx : x ∈ J) : (A.filter (G.Adj x)).card ≤ 1 :=
    (card_le_card (filter_subset_filter (G.Adj x) p.sub)).trans (full np f.c.noG f.lay.cp f.pj x hx)
  have row (x) (hx : x ∈ W) : (miss R A x).card ≤ 2 := by
    have := miss_degree R A x
    have := f.c.count (disjoint_right.mp aw hx)
    have := green x (mem_sdiff.mp hx).1
    have := light hx
    omega
  have paths (x) (hx : x ∈ W) (y) (hy : y ∈ W) (ne : x ≠ y) :
      Segment R (A ∪ W) 5 x y ∧ Segment R (A ∪ W) 7 x y := by
    rcases enough with e | many
    · have nw : 4 ≤ W.card := by
        have := le_card_sdiff (heavy B A J) J
        have := p.blue.2.1
        have := f.size
        have := f.total
        have := p.order
        have := card_le_card p.sub
        unfold W
        omega
      exact narrow_paths aw Subset.rfl nw (by decide : 1 ≤ 2) (by rw [e,np]) row
        hx hy ne (Nat.le_succ_of_le (row x hx))
    have good (z) (hz : z ∈ goodSet B G A J) : (miss R A z).card ≤ 1 := by
      obtain ⟨zj,g⟩ := mem_filter.mp hz
      have := green z zj
      have := f.c.count (disjoint_right.mp aj zj)
      have := miss_degree R A z
      rcases g with h | ⟨h,h'⟩ <;> omega
    refine wide_paths aw (good_sub B G A J) many hx hy ne ?_ ?_ ?_
    · intro u hu
      have := row x hx
      have := good u hu
      have := slot_bound R A x u
      omega
    · intro v hv
      have := row y hy
      have := good v hv
      have := slot_bound R A v y
      omega
    · intro u hu v hv
      have := good u hu
      have := good v hv
      have := slot_bound R A u v
      omega
  refine ⟨fun x hx y hy e => no_edge f.c.noR f.c.redLength (paths x hx y hy e.ne) e,?_,?_⟩
  · rcases f.c.redLength with h|h
    · rw [h]
      exact shared Subset.rfl na row
    · rw [h]
      exact fun x hx y hy ne => (paths x hx y hy ne).1
  · have := f.c.redLength
    intro h
    omega

/-- In the 6+4 split the first pool leaves exactly five or six heavy rows.
Six rows give a second stability partition. Five force equality. -/
lemma finish_single (f : Board R B G 3 m t l P Q J) (np : P.card = 6) (nq : Q.card = 4)
    (ap : A ⊆ P) (yj : Y ⊆ J) (blue : IsIndep B (Q ∪ Y)) (ny : Y.card ≤ P.card)
    (paths : Pool R A (J \ Y) t) : False := by
  let U := J \ Y
  have qy := f.qj.mono_right yj
  have dq : Disjoint (A ∪ U) Q := disjoint_union_left.mpr
    ⟨f.pq.mono_left ap,f.qj.symm.mono_left sdiff_subset⟩
  have dy : Disjoint (A ∪ U) Y := disjoint_union_left.mpr ⟨f.pj.mono ap yj,diff_disjoint J Y⟩
  have iu : IsIndep R U := paths.ind
  let d := m - U.card
  have size : U.card + d = m := Nat.add_sub_of_le (f.c.maxR _ iu)
  have bound (Z) (zy : Z ⊆ Y) (iz : IsIndep R Z)
      (deg : ∀ z ∈ Z, d+2 ≤ (Q.filter (R.Adj z)).card) : Z.card ≤ d :=
    extend_bound (f.c.rangeR le_rfl).1 f.c.noR f.c.maxR iu f.redQ size dq (dy.mono_right zy)
      paths.link iz deg
  have := f.size
  have := f.total
  have card : U.card + Y.card = J.card := card_sdiff_add_card_eq_card yj
  by_cases big : 10 ≤ Q.card + Y.card
  · obtain ⟨Z,zy,nz,iz,deg⟩ := OffDiagOdd.Bridge.stability_rows le_rfl f.c qy f.lay.cq blue
      (by omega) big
    have := bound Z zy iz (fun z hz => by have := deg z hz; omega)
    omega
  have high (x) (hx : x ∈ Y) : 3 ≤ (Q.filter (G.Adj x)).card := by
    by_contra! small
    have := f.c.count_two qy blue x hx
    have ind : IsIndep R {x} := by
      intro u hu v hv e
      rw [mem_singleton] at hu hv
      exact e.ne (hu.trans hv.symm)
    have h := bound {x} (singleton_subset_iff.mpr hx) ind
      (by intro z hz; rw [mem_singleton.mp hz]; omega)
    rw [card_singleton] at h
    omega
  have cov (x) (hx : x ∈ Q ∪ Y) (z) (hz : z ∈ Q ∪ Y) (ne : x ≠ z) :=
    (f.c.cover x z ne).imp_right (fun h => h.resolve_left (blue x hx z hz))
  exact critical nq (by omega) qy f.lay.cq f.c.noG f.c.noR f.c.redLength high cov
    (disjoint_union_right.mpr ⟨dq,dy⟩) iu (by rw [show U.card = m by omega]; exact f.c.maxR)
    paths.link

end OffDiagOdd.Bridge.Seven
