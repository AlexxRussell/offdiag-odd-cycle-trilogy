module

public import OffDiagTrilogy.ABBase

@[expose] public section

/-! Paths through the first anchor. Five-cycles need a two-edge path,
in addition to the even paths supplied by Hall's theorem. -/

open C11Stability.CorePath
open UniformBridge.Reduction
open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

variable {V : Type} {R B G : SimpleGraph V} {k m t l a : ℕ}
  {A P J U D C S : Finset V}

def Links (R : SimpleGraph V) (A U : Finset V) (t : ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v → HasSimplePathIn R (A ∪ U) (2*t-2) u v

structure Pool (R : SimpleGraph V) (A U : Finset V) (t : ℕ) : Prop where
  ind : IsIndep R U
  link : Links R A U t
  shorter : 4 ≤ t → ∀ x ∈ U, ∀ y ∈ U, x ≠ y → HasSimplePathIn R (A ∪ U) (2*t-4) x y

lemma link_two {u v z : V} (hu : u ∈ U) (hv : v ∈ U)
    (uv : u ≠ v) (hz : z ∈ A) (uz : R.Adj u z) (vz : R.Adj v z) :
    HasSimplePathIn R (A ∪ U) 2 u v := by
  have p : Segment R {v} 1 v v :=
    ⟨by decide, fun _ => v, rfl, rfl, fun _ _ => mem_singleton_self _, by intros; omega,
      by intros; omega⟩
  have q := (p.prepend (by simp [vz.ne.symm]) vz.symm).prepend (by simp [uz.ne,uv]) uz
  exact q.mono (insert_subset (mem_union_right _ hu)
    (insert_subset (mem_union_left _ hz) (singleton_subset_iff.mpr (mem_union_right _ hv))))

lemma shared (ca : C ⊆ A) (nc : 5 ≤ C.card)
    (miss : ∀ x ∈ U, (HallPaths.miss R C x).card ≤ 2) :
    Links R A U 2 := by
  intro u hu v hv ne
  have := HallPaths.slot_bound R C u v
  have := miss u hu
  have := miss v hv
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (HallPaths.slot R C u v).card by omega)
  obtain ⟨zc,uz,vz⟩ := HallPaths.mem_slot hz
  exact link_two hu hv ne (ca zc) uz vz

lemma palette_pool (hk : 4 ≤ k) (c : Palette R B G k m t l)
    (p : Paths R A U k) (two : Links R A U 2) : Pool R A U t := by
  rcases c.redLength with h|h
  · subst t
    exact ⟨fun u hu v hv e => c.noR ((p 2 le_rfl (by omega) u hu v hv e.ne).close
      (by decide) e.symm), two, fun h => by omega⟩
  · subst t
    exact ⟨p.indep hk c.noR,p.long hk,fun _ => p.short hk⟩

private lemma restrict_degree (sub : C ⊆ A) (F : SimpleGraph V) (x : V) :
    (C.filter (F.Adj x)).card ≤ (A.filter (F.Adj x)).card :=
  card_le_card fun _ hz =>
    mem_filter.mpr ⟨sub (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩

private lemma helpers {u v : V} (n : 2*k ≤ D.card) :
    2*(k-1) ≤ (D \ {u,v}).card := by
  have := le_card_sdiff ({u,v} : Finset V) D
  have h := card_insert_le u ({v} : Finset V)
  rw [card_singleton] at h
  omega

/-- A surviving good row is still designated after deleting internal columns. -/
private lemma designated {L : Finset V} (ca : C ⊆ A) :
    goodSet B G A J \ L ⊆ (J \ heavy B A J) \ L ∧
    ∀ x ∈ goodSet B G A J \ L,
      (C.filter (B.Adj x)).card = 0 ∨ (C.filter (G.Adj x)).card = 0 := by
  constructor
  · intro x hx
    obtain ⟨hx, out⟩ := mem_sdiff.mp hx
    obtain ⟨hj, hg⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj, ?_⟩, out⟩
    intro bad
    have h : 2 ≤ (A.filter (B.Adj x)).card := (mem_filter.mp bad).2
    rcases hg with h₁ | ⟨h₁, _⟩ <;> omega
  · intro x hx
    have hg : Good B G A x := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have := restrict_degree ca B x
    have := restrict_degree ca G x
    rcases hg with h | ⟨_, h⟩ <;> omega

/-- Choose the helper pool before excluding the endpoints. -/
private lemma helper_pool {L I : Finset V} {t₀ t : ℕ}
    (hk : 4 ≤ k) (np : P.card + a = 2*k) (na : P.card ≤ A.card + 1)
    (loss : L.card ≤ a) (ni : I.card + t₀ = L.card) (nonempty : 0 < L.card → 0 < t₀)
    (pairs : t ≤ t₀) (nu : 2*k ≤ ((J \ heavy B A J) \ L).card)
    (width : 0 < a → 2*a + (P.card - A.card) + 2 ≤ k ∨
      (2*a + (P.card - A.card) + 1 ≤ k ∧ 5*k ≤ 2*(goodSet B G A J).card)) :
    ∃ D ⊆ (J \ heavy B A J) \ L, 2*k ≤ D.card ∧
      ((k+3 ≤ (A \ I).card ∧ k+2+t ≤ (A \ I).card) ∨
       (k+2 ≤ (A \ I).card ∧ k+1+t ≤ (A \ I).card ∧
         ∀ x ∈ D, ((A \ I).filter (B.Adj x)).card = 0 ∨
           ((A \ I).filter (G.Adj x)).card = 0)) := by
  have cols := le_card_sdiff I A
  by_cases ha : a = 0
  · exact ⟨_, Subset.rfl, nu, .inl ⟨by omega, by omega⟩⟩
  have spare : 1 ≤ a - L.card + t₀ := by
    by_cases h : 0 < L.card
    · have := nonempty h
      omega
    omega
  rcases width (Nat.pos_of_ne_zero ha) with wide | ⟨balanced, many⟩
  · exact ⟨_, Subset.rfl, nu, .inl ⟨by omega, by omega⟩⟩
  obtain ⟨sub, des⟩ := designated (J := J) (B := B) (G := G) (L := L)
    (show A \ I ⊆ A from sdiff_subset)
  have := le_card_sdiff L (goodSet B G A J)
  exact ⟨_, sub, by omega, .inr ⟨by omega, by omega, des⟩⟩

/-- Trim on P, then restrict to A. Both applications of this lemma have
at least `2*k` rows left even after the largest permitted loss. -/
lemma build_pool (trim : Trim V k) (hall : Hall V k) (hk : 4 ≤ k)
    (c : Palette R B G k m t l) (ha : 2*a ≤ k-1) (np : P.card + a = 2*k)
    (cl : IsCliqueSet G P) (pj : Disjoint P J) (ap : A ⊆ P) (na : P.card ≤ A.card + 1)
    (nw : 2*k + a ≤ (J \ heavy B A J).card)
    (width : 0 < a → 2*a + (P.card - A.card) + 2 ≤ k ∨
      (2*a + (P.card - A.card) + 1 ≤ k ∧ 5*k ≤ 2*(goodSet B G A J).card)) :
    ∃ U ⊆ J \ heavy B A J, (J \ heavy B A J).card ≤ U.card + a ∧
      Pool R A U t ∧
      (a = 0 → ∀ x ∈ U, A.card ≤ (A.filter (R.Adj x)).card + 2) := by
  let W := J \ heavy B A J
  obtain ⟨L,I,t₀,T,lw,_,loss,ni,pos,pairs,ends,sep,green⟩ :=
    trim (a := a) (W := W) (by omega) np c.noG cl (pj.mono_right sdiff_subset) ap na
  let U := W \ L
  let C := A \ I
  have ca : C ⊆ A := sdiff_subset
  have uw : U ⊆ W := sdiff_subset
  have au := pj.mono ap (uw.trans sdiff_subset)
  have cu := au.mono_left ca
  have count : U.card + L.card = W.card := card_sdiff_add_card_eq_card lw
  change 2*k + a ≤ W.card at nw
  have nu : 2*k ≤ U.card := by omega
  have blue (x) (hx : x ∈ U) : (A.filter (B.Adj x)).card ≤ 1 := by
    obtain ⟨hj, out⟩ := mem_sdiff.mp (uw hx)
    by_contra! bad
    exact out (mem_filter.mpr ⟨hj,bad⟩)
  obtain ⟨D,du,nd,width'⟩ := helper_pool hk np na loss ni pos pairs nu width
  refine ⟨U, uw, show W.card ≤ U.card + a by omega, palette_pool hk c ?_ ?_, ?_⟩
  · intro j hj jk u hu v hv ne
    let H := D \ {u,v}
    have rows (x) (hx : x ∈ U) :=
      And.intro ((restrict_degree ca B x).trans (blue x hx)) (green x hx)
    have p : HasSimplePathIn R (C ∪ U) (2*j) u v := by
      refine hall (H := H) hj jk cu hu hv ne (sdiff_subset.trans du)
        (by simp [H]) (by simp [H]) (helpers nd)
        (fun x hx z hz => c.cover x z (apart cu.symm hx hz)) ends sep
        (by intro four; omega) rows ?_
      exact width'.imp_right fun ⟨h₁,h₂,h₃⟩ =>
        ⟨h₁,h₂,fun x hx => h₃ x (mem_sdiff.mp hx).1⟩
    exact C11Stability.CorePath.Segment.mono p (union_subset_union ca Subset.rfl)
  · obtain ⟨E,ec,nc,thin⟩ := HallPaths.thin_pairs C (T := T) (fun D h => (ends D h).2)
    have wide : 5 ≤ E.card := by
      have := le_card_sdiff I A
      change (A \ I).card ≤ E.card + T.card at nc
      by_cases h : 0 < a
      · rcases width h with w | ⟨w,_⟩ <;> omega
      omega
    refine shared (ec.trans ca) wide ?_
    intro x hx
    have cov (y) (hy : y ∈ U) (z) (hz : z ∈ C) := c.cover y z (apart cu.symm hy hz)
    have := HallPaths.miss_count ec cov x hx
    have := (restrict_degree ca B x).trans (blue x hx)
    have hthin : (E ∩ C.filter (G.Adj x)).card ≤ 1 := HallPaths.thin_bound thin (green x hx)
    omega
  · intro zero x hx
    have emptyI : I = ∅ := card_eq_zero.mp (by omega)
    have emptyT : T = ∅ := card_eq_zero.mp (by omega)
    have g := green x hx
    simp only [emptyI, sdiff_empty, emptyT, notMem_empty, or_false] at g
    have hg : (A.filter (G.Adj x)).card ≤ 1 := by simpa using g
    have := c.count (disjoint_left.mp au.symm hx)
    have := blue x hx
    omega

end OffDiagOdd.Bridge
