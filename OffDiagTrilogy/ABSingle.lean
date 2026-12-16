module

public import OffDiagTrilogy.ABDeficit

@[expose] public section

/-! The single-anchor contradiction and its equality case. -/

open UniformBridge.Reduction C11Stability.CorePath
open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {A P Q J U Y : Finset V}
  {k m t l a b d : ℕ}

lemma Palette.rangeR (c : Palette R B G k m t l) (hk : 3 ≤ k) : 2 ≤ t ∧ t ≤ k := by
  have := c.redLength
  omega

abbrev Critical (V : Type) (k : ℕ) : Prop :=
  ∀ {R G : SimpleGraph V} {Q Y A U : Finset V} {t : ℕ},
    Q.card = k+1 → Y.card = 2*k-1 → Disjoint Q Y → IsCliqueSet G Q →
    ¬ cycleGraph (2*k+1) ⊑ G → ¬ cycleGraph (2*t+1) ⊑ R → (t = 2 ∨ t = k) →
    (∀ x ∈ Y, k ≤ (Q.filter (G.Adj x)).card) →
    (∀ x ∈ Q ∪ Y, ∀ z ∈ Q ∪ Y, x ≠ z → R.Adj x z ∨ G.Adj x z) →
    Disjoint (A ∪ U) (Q ∪ Y) → IsIndep R U → AlphaBound R U.card →
    Links R A U t → False

lemma critical_large (hk : 4 ≤ k) : Critical V k := by
  intro R G Q Y A U t nq ny qy cl ng nr len high cov ds ind maxU path
  rcases len with e | e <;> subst t
  · obtain ⟨K,_,nk,red⟩ := tight_red_clique hk qy nq ny cl ng high cov
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < K.card by omega)
    exact nr ((clique_segment (n := 5) (by decide) (by omega) red hu hv ne).close
      (by decide) (red v hv u hu ne.symm))
  · refine tight_clique_conflict hk qy nq ny cl ng nr high cov ds ind maxU ?_
    rw [show 2*k-1 = 2*k-2+1 by omega]
    exact path

/-- When the second side has enough room, thin its green forest too.
On four surviving columns a third row rules out every red edge for t = 2. -/
lemma small_rows (trim : Trim V k) (hk : 4 ≤ k) (f : Board R B G k m t l P Q J)
    (nq : Q.card + b = 2*k) (hb : b+2 ≤ k) (qy : Disjoint Q Y)
    (blue : IsIndep B (Q ∪ Y)) (room : d+2+2*b+1 ≤ 2*k) (ny : d+b+3 ≤ Y.card)
    (dq : Disjoint (A ∪ U) Q) (dy : Disjoint (A ∪ U) Y)
    (p : Pool R A U t) (size : U.card + d = m) : False := by
  obtain ⟨Z,zy,C,cq,nz,nc,dense⟩ := thin_rows trim f.c (by omega) nq qy f.lay.cq blue
  have deg (z) (hz : z ∈ Z) : d+2 ≤ (Q.filter (R.Adj z)).card := by
    have := dense z hz
    have := card_le_card (filter_subset_filter (R.Adj z) cq)
    omega
  have bad : Z.card ≤ d := by
    rcases f.c.redLength with h | h
    · subst t
      exact extend_bound (by decide) f.c.noR f.c.maxR p.ind f.redQ size dq (dy.mono_right zy)
        p.link (dense_indep f.c.noR (qy.mono cq zy) (by omega) (by omega) dense) deg
    · subst t
      exact (deficit_elim hk f.c.noR f.c.maxR p.ind f.redQ size dq (dy.mono_right zy)
        (qy.mono_right zy) p.link (p.shorter hk) deg).2
  omega

/-- With zero deficit even a singleton cannot meet the degree condition.
At equality this forces the common-neighborhood endgame. -/
private lemma boundary (tight : Critical V k) (c : Palette R B G k m t l)
    (nq : Q.card = k+1) (ny : Y.card = 2*k-1) (qy : Disjoint Q Y)
    (cl : IsCliqueSet G Q) (blue : IsIndep B (Q ∪ Y))
    (ds : Disjoint (A ∪ U) (Q ∪ Y)) (paths : Pool R A U t) (nu : U.card = m)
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
  refine tight nq ny qy cl c.noG c.noR c.redLength high cover ds paths.ind
    (by rw [nu]; exact c.maxR) paths.link

/-- All single-anchor cases use the same two shorter paths and the
same disjointness argument. Only the source of the qualifying rows varies. -/
lemma single_anchor (trim : Trim V k) (tight : Critical V k)
    (hk : 4 ≤ k) (f : Board R B G k m t l P Q J)
    (np : P.card + a = 2*k) (nq : Q.card + b = 2*k)
    (ab : a ≤ b) (other : 0 < a ∨ 2 ≤ b) (ap : A ⊆ P) (yj : Y ⊆ J)
    (blue : IsIndep B (Q ∪ Y)) (ny : Y.card ≤ P.card)
    (uw : U ⊆ J \ Y) (loss : (J \ Y).card ≤ U.card + a) (paths : Pool R A U t) :
    False := by
  have qy := f.qj.mono_right yj
  have dq := disjoint_union_left.mpr
    ⟨f.pq.mono_left ap, f.qj.symm.mono_left (uw.trans sdiff_subset)⟩
  have dy := disjoint_union_left.mpr
    ⟨f.pj.mono ap yj, (diff_disjoint J Y).mono_left uw⟩
  have iu := paths.ind
  let d := m - U.card
  have size : U.card + d = m := Nat.add_sub_of_le (f.c.maxR _ iu)
  have bound (Z) (zy : Z ⊆ Y) (iz : IsIndep R Z)
      (deg : ∀ z ∈ Z, d+2 ≤ (Q.filter (R.Adj z)).card) : Z.card ≤ d :=
    extend_bound (f.c.rangeR (by omega)).1 f.c.noR f.c.maxR iu f.redQ size dq (dy.mono_right zy)
      paths.link iz deg
  have deficit : d + 2*(a+b) + 1 ≤ Y.card + a := by
    have := f.size
    have := f.total
    have := card_sdiff_add_card_eq_card yj
    omega
  by_cases small : 0 < a ∨ Y.card ≤ 2*k-2
  · exact small_rows trim hk f nq (by omega) qy blue (by omega) (by omega) dq dy paths size
  by_cases big : 3*k+1 ≤ Q.card + Y.card
  · obtain ⟨Z,zy,nz,iz,deg⟩ := OffDiagOdd.Bridge.stability_rows (by omega) f.c qy f.lay.cq blue
      (by omega) big
    have := bound Z zy iz (fun z hz => by have := deg z hz; omega)
    omega
  have zero : d = 0 := by omega
  rw [zero] at bound
  have single (Z) (zy : Z ⊆ Y) (deg : ∀ z ∈ Z, 2 ≤ (Q.filter (R.Adj z)).card) :
      Z.card ≤ 0 := by
    by_contra! pos
    obtain ⟨z,hz⟩ := card_pos.mp pos
    have := bound {z} (singleton_subset_iff.mpr (zy hz))
      (by intro u hu v hv e; simp only [mem_singleton] at hu hv; exact e.ne (hu.trans hv.symm))
      (by simpa using deg z hz)
    simp at this
  exact boundary tight f.c (by omega) (by omega) qy f.lay.cq blue
    (disjoint_union_right.mpr ⟨dq,dy⟩) paths (by omega) single

end OffDiagOdd.Bridge
