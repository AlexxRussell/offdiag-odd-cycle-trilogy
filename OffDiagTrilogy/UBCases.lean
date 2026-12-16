module

public import OffDiagTrilogy.UBDoubleAnchor

@[expose] public section

/-! Eliminate every prepared frame, including the boundary below the
two-colour stability threshold. -/

open SimpleGraph Finset
open scoped Classical

namespace UniformBridge.Reduction

abbrev Few (V : Type) (k : ℕ) : Prop :=
  ∀ {G : SimpleGraph V} {Q Y : Finset V} {b : ℕ},
    b ≤ k-1 → Q.card + b = 2*k → ¬ cycleGraph (2*k+1) ⊑ G →
    IsCliqueSet G Q → Disjoint Q Y →
    (Y.filter (fun x => b+2 ≤ (Q.filter (G.Adj x)).card)).card ≤ b

abbrev Rows (V : Type) (k : ℕ) : Prop :=
  ∀ {R B G : SimpleGraph V} {Q Y : Finset V} {m : ℕ},
    Colors R B G k m → Disjoint Q Y → IsCliqueSet G Q → IsIndep B (Q ∪ Y) →
    3 ≤ Q.card → 3*k+1 ≤ Q.card + Y.card →
    ∃ Z ⊆ Y, Q.card + Y.card ≤ Z.card + 2*k + 1 ∧
      ∀ z ∈ Z, Q.card ≤ (Q.filter (R.Adj z)).card + 1

abbrev Tight (V : Type) (k : ℕ) : Prop :=
  ∀ {R G : SimpleGraph V} {Q Y A U : Finset V},
    Q.card = k+1 → Y.card = 2*k-1 → Disjoint Q Y → IsCliqueSet G Q →
    ¬ cycleGraph (2*k+1) ⊑ G → ¬ cycleGraph (2*k+1) ⊑ R →
    (∀ x ∈ Y, k ≤ (Q.filter (G.Adj x)).card) →
    (∀ x ∈ Q ∪ Y, ∀ z ∈ Q ∪ Y, x ≠ z → R.Adj x z ∨ G.Adj x z) →
    Disjoint (A ∪ U) (Q ∪ Y) → IsIndep R U → AlphaBound R U.card →
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → C11Stability.CorePath.Segment R (A ∪ U) (2*k-1) u v) →
    False

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U Y : Finset V} {k m a b d : ℕ}

/-- Discard at most b high green rows. All remaining rows qualify for
the deficit bound as soon as Q has at least d + b + 3 vertices. -/
private lemma filter_rows (few : Few V k) (c : Colors R B G k m)
    (hb : b ≤ k-1) (nq : Q.card + b = 2*k) (qy : Disjoint Q Y)
    (cl : IsCliqueSet G Q) (blue : IsIndep B (Q ∪ Y)) (room : d+b+3 ≤ Q.card) :
    ∃ Z ⊆ Y, Y.card ≤ Z.card + b ∧ ∀ z ∈ Z, d+2 ≤ (Q.filter (R.Adj z)).card := by
  let E := Y.filter (fun x => b+2 ≤ (Q.filter (G.Adj x)).card)
  have bound : E.card ≤ b := few hb nq c.noG cl qy
  refine ⟨Y \ E, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card (show E ⊆ Y from filter_subset _ _)
    omega
  · intro z hz
    obtain ⟨hy, out⟩ := mem_sdiff.mp hz
    have := c.count_two qy blue z hy
    have ng : ¬ b+2 ≤ (Q.filter (G.Adj z)).card :=
      fun h => out (mem_filter.mpr ⟨hy, h⟩)
    omega

/-- With zero deficit even a singleton cannot meet the degree condition.
At equality this forces the common-neighborhood endgame. -/
private lemma boundary (tight : Tight V k) (hk : 4 ≤ k) (c : Colors R B G k m)
    (nq : Q.card = k+1) (ny : Y.card = 2*k-1) (qy : Disjoint Q Y)
    (cl : IsCliqueSet G Q) (blue : IsIndep B (Q ∪ Y))
    (ds : Disjoint (A ∪ U) (Q ∪ Y)) (paths : Paths R A U k) (nu : U.card = m)
    (single : ∀ Z ⊆ Y, (∀ z ∈ Z, 2 ≤ (Q.filter (R.Adj z)).card) → Z.card ≤ 0) :
    False := by
  have high (x) (hx : x ∈ Y) : k ≤ (Q.filter (G.Adj x)).card := by
    have red : ¬ 2 ≤ (Q.filter (R.Adj x)).card := by
      intro h
      have := single {x} (singleton_subset_iff.mpr hx) (by simpa using h)
      rw [card_singleton] at this
      omega
    have := c.count_two qy blue x hx
    omega
  have cover (x) (hx : x ∈ Q ∪ Y) (z) (hz : z ∈ Q ∪ Y) (ne : x ≠ z) :=
    (c.cover x z ne).imp_right (fun h => h.resolve_left (blue x hx z hz))
  refine tight nq ny qy cl c.noG c.noR high cover ds (paths.indep hk c.noR)
    (by rw [nu]; exact c.maxR) ?_
  rw [show 2*k-1 = 2*k-2+1 by omega]
  exact paths.long hk

/-- All single-anchor cases use the same two shorter paths and the
same disjointness argument. Only the source of the qualifying rows varies. -/
lemma single_anchor (few : Few V k) (rows : Rows V k) (tight : Tight V k)
    (hk : 4 ≤ k) (f : Frame R B G k m P Q J)
    (np : P.card + a = 2*k) (nq : Q.card + b = 2*k) (sum : a+b ≤ k-1)
    (other : 0 < a ∨ 2 ≤ b) (ap : A ⊆ P) (yj : Y ⊆ J)
    (blue : IsIndep B (Q ∪ Y)) (ny : Y.card ≤ P.card)
    (uw : U ⊆ J \ Y) (loss : (J \ Y).card ≤ U.card + a) (paths : Paths R A U k) :
    False := by
  have qy := f.qj.mono_right yj
  have dq := disjoint_union_left.mpr
    ⟨f.pq.mono_left ap, f.qj.symm.mono_left (uw.trans sdiff_subset)⟩
  have dy := disjoint_union_left.mpr
    ⟨f.pj.mono ap yj, (diff_disjoint J Y).mono_left uw⟩
  have iu := paths.indep hk f.c.noR
  let d := m - U.card
  have size : U.card + d = m := Nat.add_sub_of_le (f.c.maxR _ iu)
  have bound (Z) (zy : Z ⊆ Y) (deg : ∀ z ∈ Z, d+2 ≤ (Q.filter (R.Adj z)).card) :
      Z.card ≤ d :=
    (deficit_elim hk f.c.noR f.c.maxR iu f.redQ size dq (dy.mono_right zy)
      (qy.mono_right zy) (paths.long hk) (paths.short hk) deg).2
  have deficit : d + 2*(a+b) + 1 ≤ Y.card + a := by
    have := f.size
    have := f.total
    have := card_sdiff_add_card_eq_card yj
    omega
  by_cases small : 0 < a ∨ Y.card ≤ 2*k-2
  · obtain ⟨Z,zy,nz,deg⟩ :=
      filter_rows (d := d) few f.c (by omega) nq qy f.lay.cq blue (by omega)
    have := bound Z zy deg
    omega
  by_cases big : 3*k+1 ≤ Q.card + Y.card
  · obtain ⟨Z,zy,nz,deg⟩ := rows f.c qy f.lay.cq blue (by omega) big
    have := bound Z zy (fun z hz => by have := deg z hz; omega)
    omega
  have zero : d = 0 := by omega
  rw [zero] at bound
  exact boundary tight hk f.c (by omega) (by omega) qy f.lay.cq blue
    (disjoint_union_right.mpr ⟨dq,dy⟩) paths (by omega) bound

/-- Start with the blue-heavy set defined on the full initial anchor.
The first trimming works in all cases, and loses no labels when a = 0. -/
lemma eliminate_frame (trim : Trim V k) (hall : Hall V k) (few : Few V k)
    (rows : Rows V k) (tight : Tight V k) (hk : 4 ≤ k) (f : Frame R B G k m P Q J)
    (np : P.card + a = 2*k) (nq : Q.card + b = 2*k) (ab : a ≤ b) (sum : a+b ≤ k-1)
    (ap : A ⊆ P) (na : P.card ≤ A.card + 1)
    (blue : IsIndep B (Q ∪ heavy B A J)) (ny : (heavy B A J).card ≤ P.card)
    (second : a = 0 → b ≤ 1 → Disjoint (heavy B A J) (heavy B Q J) ∧
      IsIndep B (A ∪ heavy B Q J) ∧ (heavy B Q J).card ≤ 2*k)
    (width : 0 < a → 2*a + (P.card - A.card) + 2 ≤ k ∨
      (2*a + (P.card - A.card) + 1 ≤ k ∧ 5*k ≤ 2*(goodSet B G A J).card)) : False := by
  have yj : heavy B A J ⊆ J := filter_subset _ _
  have nw : 2*k + a ≤ (J \ heavy B A J).card := by
    have := f.size
    have := f.total
    have := card_sdiff_add_card_eq_card yj
    omega
  obtain ⟨U,uw,loss,paths,dense⟩ := anchor trim hall hk f.c (by omega) np f.lay.cp f.pj
    ap na nw width
  by_cases other : 0 < a ∨ 2 ≤ b
  · exact single_anchor few rows tight hk f np nq sum other ap yj blue ny uw loss paths
  have zero : a = 0 := by omega
  have small : b ≤ 1 := by omega
  obtain ⟨sep,_,nx⟩ := second zero small
  exact double_anchor trim hall hk f (by omega) nq small ap na yj ny sep nx uw
    (by omega) (paths.indep hk f.c.noR) (dense zero)


end UniformBridge.Reduction
