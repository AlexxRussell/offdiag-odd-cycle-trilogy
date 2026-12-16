module

public import OffDiagTrilogy.UBBase

@[expose] public section

/-!
# Deficit extension for odd cycles

A path in the support `A ∪ U` can be closed through exterior vertices in
`Q` and `Y`. We count path lengths in edges, so a path of length `2*k`
already has the required `2*k+1` vertices.
-/

namespace UniformBridge

open SimpleGraph Finset C11Stability.CorePath
open scoped Classical

variable {V : Type} {R : SimpleGraph V} {k : ℕ}

section Closures

variable {S : Finset V} {u v : V}

lemma cycle_of_edge_path (hk : 4 ≤ k) (e : R.Adj u v)
    (p : HasSimplePathIn R S (2 * k) u v) : cycleGraph (2 * k + 1) ⊑ R :=
  Segment.close p (by omega) e.symm

lemma cycle_of_ext1_path (hk : 4 ≤ k) {x : V} (p : HasSimplePathIn R S (2 * k - 1) u v)
    (hx : x ∉ S) (e : R.Adj v x) (e' : R.Adj x u) : cycleGraph (2 * k + 1) ⊑ R := by
  have step := Segment.prepend p hx e'
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at step
  exact cycle_of_edge_path hk e.symm step

lemma cycle_of_ext2_path (hk : 4 ≤ k) {x y : V} (p : HasSimplePathIn R S (2 * k - 2) u v)
    (hx : x ∉ S) (hy : y ∉ S) (hv : R.Adj v x) (e : R.Adj x y) (hu : R.Adj y u) :
    cycleGraph (2 * k + 1) ⊑ R := by
  have step := Segment.prepend p hy hu
  rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega] at step
  exact cycle_of_ext1_path hk step (by simp [hx, e.ne]) hv e

lemma cycle_of_ext4_path (hk : 4 ≤ k) {a b c d : V}
    (p : HasSimplePathIn R S (2 * k - 4) u v)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S) (nd : [a,b,c,d].Nodup)
    (e1 : R.Adj v a) (e2 : R.Adj a b) (e3 : R.Adj b c) (e4 : R.Adj c d) (e5 : R.Adj d u) :
    cycleGraph (2 * k + 1) ⊑ R := by
  have first := Segment.prepend p hd e5
  have second := first.prepend (u := c) (by simp [hc, e4.ne]) e4
  rw [show 2 * k - 4 + 1 + 1 = 2 * k - 2 by omega] at second
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  exact cycle_of_ext2_path hk second (by simp [ha, nd.1.2.1, nd.1.2.2])
    (by simp [hb, nd.2.1.1, nd.2.1.2]) e1 e2 e3

end Closures


section Deficit
variable {A U Q Y : Finset V} {m d : ℕ}

/-- Replacing the neighbors of D in U by D yields another independent set. -/
lemma deficit_neighborhood_bound (bound : AlphaBound R m) (hu : IsIndep R U)
    (hq : IsIndep R Q) (ds : Disjoint U Q) (size : U.card + d = m)
    (D : Finset V) (sub : D ⊆ Q) :
    D.card ≤ (U.filter (fun x => ∃ q ∈ D, R.Adj q x)).card + d := by
  let N := U.filter (fun x => ∃ q ∈ D, R.Adj q x)
  have i : IsIndep R ((U \ N) ∪ D) := by
    refine indep_union (hu.mono sdiff_subset) (hq.mono sub) ?_
    intro x hx q hq' e
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, q, hq', e.symm⟩)
  have b := bound _ i
  rw [card_union_of_disjoint (ds.mono sdiff_subset sub)] at b
  have := card_sdiff_add_card_eq_card (show N ⊆ U from filter_subset _ _)
  change D.card ≤ N.card + d
  omega

/-- The two-edge route y–q–u into the independent set U. -/
structure DeficitAttachment (R : SimpleGraph V) (Q U : Finset V) (y q u : V) : Prop where
  memQ : q ∈ Q
  memU : u ∈ U
  yq : R.Adj y q
  qu : R.Adj q u

/-- For y = z this says that the edges between the Q-neighbors of y and U
contain a matching of size two. -/
def DeficitPair (R : SimpleGraph V) (Q U : Finset V) (y z : V) : Prop :=
  ∃ q u r v, DeficitAttachment R Q U y q u ∧ DeficitAttachment R Q U z r v ∧ q ≠ r ∧ u ≠ v

lemma deficit_matching (bound : AlphaBound R m) (hu : IsIndep R U) (hq : IsIndep R Q)
    (ds : Disjoint U Q) (size : U.card + d = m) {y : V}
    (deg : d + 2 ≤ (Q.filter (R.Adj y)).card) : DeficitPair R Q U y y := by
  let D := Q.filter (R.Adj y)
  have sub : D ⊆ Q := filter_subset _ _
  have expand := deficit_neighborhood_bound bound hu hq ds size
  have two : 2 ≤ (U.filter (fun x => ∃ q ∈ D, R.Adj q x)).card := by
    have := expand D sub
    change d + 2 ≤ D.card at deg
    omega
  obtain ⟨u, huN, v, hvN, uv⟩ := exists_two_distinct two two
  obtain ⟨hu', q, hq', qu⟩ := mem_filter.mp huN
  obtain ⟨hv, r, hr, rv⟩ := mem_filter.mp hvN
  have route {a t : V} (ha : a ∈ D) (ht : t ∈ U) (at' : R.Adj a t) :
      DeficitAttachment R Q U y a t :=
    ⟨sub ha, ht, (mem_filter.mp ha).2, at'⟩
  by_cases qr : q = r
  · subst r
    -- The common q reaches both u and v. Removing q still leaves a neighbor in U.
    have one : 0 < (U.filter (fun x => ∃ s ∈ D \ {q}, R.Adj s x)).card := by
      have := expand (D \ {q}) (sdiff_subset.trans sub)
      have rem := le_card_sdiff ({q} : Finset V) D
      rw [card_singleton] at rem
      change d + 2 ≤ D.card at deg
      omega
    obtain ⟨w, hwN⟩ := card_pos.mp one
    obtain ⟨hw, s, hs, sw⟩ := mem_filter.mp hwN
    obtain ⟨hsD, hsq⟩ := mem_sdiff.mp hs
    have sq : s ≠ q := by simpa using hsq
    by_cases wu : w = u
    · subst w
      exact ⟨s, u, q, v, route hsD hw sw, route hr hv rv, sq, uv⟩
    exact ⟨s, w, q, u, route hsD hw sw, route hq' hu' qu, sq, wu⟩
  exact ⟨q, u, r, v, route hq' hu' qu, route hr hv rv, qr, uv⟩

/-- If each edge for z hits both matched edges for y, it is a crossed edge.
Such an edge can be used for y, freeing the other edge of z's matching for z. -/
lemma deficit_crossed_choice {y z : V} (my : DeficitPair R Q U y y)
    (mz : DeficitPair R Q U z z) : DeficitPair R Q U y z := by
  obtain ⟨q₁, u₁, q₂, u₂, a₁, a₂, nq, nu⟩ := my
  obtain ⟨r₁, v₁, r₂, v₂, b₁, b₂, nr, nv⟩ := mz
  by_contra bad
  have meets {q u r v : V} (a : DeficitAttachment R Q U y q u)
      (b : DeficitAttachment R Q U z r v) : q = r ∨ u = v := by
    by_cases eq : q = r
    · exact Or.inl eq
    exact Or.inr (by_contra fun ne => bad ⟨q, u, r, v, a, b, eq, ne⟩)
  have crossed {r v : V} (b : DeficitAttachment R Q U z r v) :
      (q₁ = r ∧ u₂ = v) ∨ (q₂ = r ∧ u₁ = v) := by
    rcases meets a₁ b with h | h <;> rcases meets a₂ b with k | k
    · exact (nq (h.trans k.symm)).elim
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr ⟨k, h⟩
    · exact (nu (h.trans k.symm)).elim
  have yr : R.Adj y r₁ := by
    rcases crossed b₁ with ⟨h, _⟩ | ⟨h, _⟩
    · exact h ▸ a₁.yq
    · exact h ▸ a₂.yq
  exact bad ⟨r₁, v₁, r₂, v₂, ⟨b₁.memQ, b₁.memU, yr, b₁.qu⟩, b₂, nr, nv⟩

/-- Deficit extension. An edge from `U` to `Y` closes a path of length
`2*k-2` through one attachment. An edge inside `Y` closes a path of length
`2*k-4` through two disjoint attachments. -/
lemma deficit_elim (hk : 4 ≤ k) (no : ¬ cycleGraph (2 * k + 1) ⊑ R) (bound : AlphaBound R m)
    (hu : IsIndep R U) (hq : IsIndep R Q) (size : U.card + d = m)
    (dq : Disjoint (A ∪ U) Q) (dy : Disjoint (A ∪ U) Y) (qy : Disjoint Q Y)
    (long : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) (2 * k - 2) u v)
    (short : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) (2 * k - 4) u v)
    (deg : ∀ y ∈ Y, d + 2 ≤ (Q.filter (R.Adj y)).card) :
    IsIndep R (U ∪ Y) ∧ Y.card ≤ d := by
  have pair (y) (hy : y ∈ Y) : DeficitPair R Q U y y :=
    deficit_matching bound hu hq (disjoint_union_left.mp dq).2 size (deg y hy)
  have nq := disjoint_left.mp dq.symm
  have ny := disjoint_left.mp dy.symm
  have cross : ∀ u ∈ U, ∀ y ∈ Y, ¬ R.Adj u y := by
    intro u hu' y hy e
    have close {q v : V} (a : DeficitAttachment R Q U y q v) (vu : v ≠ u) : False :=
      no (cycle_of_ext2_path hk (long v a.memU u hu' vu) (ny hy) (nq a.memQ) e a.yq a.qu)
    obtain ⟨q, v, r, w, a, b, _, vw⟩ := pair y hy
    by_cases vu : v = u
    · exact close b (fun h => vw (vu.trans h.symm))
    exact close a vu
  have iy : IsIndep R Y := by
    intro y hy z hz e
    obtain ⟨q, u, r, v, a, b, qr, uv⟩ := deficit_crossed_choice (pair y hy) (pair z hz)
    have nd : [r,z,y,q].Nodup := by
      simp [apart qy b.memQ hz, apart qy b.memQ hy, qr.symm, e.ne.symm,
        apart qy.symm hz a.memQ, apart qy.symm hy a.memQ]
    exact no (cycle_of_ext4_path hk (short u a.memU v b.memU uv)
      (nq b.memQ) (ny hz) (ny hy) (nq a.memQ) nd b.qu.symm b.yq.symm e.symm a.yq a.qu)
  have ind := indep_union hu iy cross
  have b := bound _ ind
  rw [card_union_of_disjoint (disjoint_union_left.mp dy).2] at b
  exact ⟨ind, by omega⟩


end Deficit

end UniformBridge
