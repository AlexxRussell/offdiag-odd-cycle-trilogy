module

public import OffDiagTrilogy.ABSevenInsert
public import OffDiagTrilogy.ABSingle

@[expose] public section

/-! The four-plus-five equality case. The forced common green triple
leaves a red clique of order six. -/

open SimpleGraph Finset UniformBridge
open scoped Classical

namespace OffDiagOdd.Bridge

namespace Seven
variable {V : Type} {G R : SimpleGraph V} {Q Y A U S K : Finset V} {k : ℕ}

namespace Insertion

/-- Put the adjacent rows together, and use the spare point of Q and
k - 2 further rows in the other gaps between the k vertices of S. -/
theorem double_insertion_cycle (hk : 3 ≤ k) (ds : Disjoint Q Y)
    (cl : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (sub : S ⊆ Q) (ns : S.card = k) (ny : k ≤ Y.card)
    (cross : ∀ y ∈ Y, ∀ z ∈ S, G.Adj y z)
    {w u v : V} (hw : w ∈ Q \ S) (hu : u ∈ Y) (hv : v ∈ Y) (uv : G.Adj u v) :
    cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨wq,ws⟩ := mem_sdiff.mp hw
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨H,inc,nh⟩ := exists_subset_card_eq
    (show k - 2 ≤ ((Y.erase u).erase v).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨uv.ne.symm,hv⟩), card_erase_of_mem hu]
      omega)
  have hy : H ⊆ Y := inc.trans ((erase_subset _ _).trans (erase_subset _ _))
  have wh : w ∉ H := fun h => disjoint_left.mp ds wq (hy h)
  have sep : Disjoint S (insert w H) :=
    disjoint_insert_right.mpr ⟨ws, ds.mono sub hy⟩
  have adj : ∀ z ∈ S, ∀ y ∈ insert w H, G.Adj z y := by
    intro z hz y h
    rcases mem_insert.mp h with rfl | mem
    · exact cl z (sub hz) _ wq (fun e => ws (e ▸ hz))
    · exact (cross y (hy mem) z hz).symm
  have path := C11Stability.CorePath.alternate_same (m := k - 1)
    (by omega) sep (by omega) (by rw [card_insert_of_notMem wh]; omega) adj ha hb ab
  have fresh (z : V) (hz : z ∈ Y) (h : z ∉ H) : z ∉ S ∪ insert w H := by
    have zq := disjoint_right.mp ds hz
    have zs : z ∉ S := fun t => zq (sub t)
    have zw : z ≠ w := fun e => zq (e ▸ wq)
    simp [zs,zw,h]
  have nv := fresh v hv (fun h => (mem_erase.mp (inc h)).1 rfl)
  have nu := fresh u hu (fun h => (mem_erase.mp (mem_erase.mp (inc h)).2).1 rfl)
  have p := (path.prepend nv (cross v hv a ha)).prepend
    (fun h => (mem_insert.mp h).elim uv.ne nu) uv
  rw [show 2 * (k - 1) + 1 + 1 + 1 = 2 * k + 1 by omega] at p
  exact p.close (by omega) (cross u hu b hb).symm

end Insertion

/-- The tight green degree condition forces a red clique of order 2k.
Only the absence of the green cycle is needed for this step. -/
theorem tight_red_clique (hk : k = 3) (ds : Disjoint Q Y)
    (nq : Q.card = k + 1) (ny : Y.card = 2 * k - 1)
    (cl : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (noG : ¬ cycleGraph (2 * k + 1) ⊑ G)
    (deg : ∀ x ∈ Y, k ≤ (Q.filter (G.Adj x)).card)
    (cover : ∀ x ∈ Q ∪ Y, ∀ z ∈ Q ∪ Y, x ≠ z → R.Adj x z ∨ G.Adj x z) :
    ∃ K ⊆ Q ∪ Y, K.card = 2 * k ∧ ∀ x ∈ K, ∀ z ∈ K, x ≠ z → R.Adj x z := by
  subst k
  obtain ⟨S,sub,ns,same⟩ := common (r := 3) (by omega) noG cl ds (by decide) (by omega) deg
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Q \ S).card by
    rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨wq,ws⟩ := mem_sdiff.mp hw
  have wy := disjoint_left.mp ds wq
  have cross : ∀ y ∈ Y, ∀ z ∈ S, G.Adj y z := by
    intro y hy z hz
    rw [← same y hy] at hz
    exact (mem_filter.mp hz).2
  have miss : ∀ y ∈ Y, ¬ G.Adj y w := by
    intro y hy yw
    exact ws ((same y hy) ▸ mem_filter.mpr ⟨wq,yw⟩)
  have incl : insert w Y ⊆ Q ∪ Y := insert_subset (mem_union_left _ wq) subset_union_right
  refine ⟨insert w Y, incl, by rw [card_insert_of_notMem wy]; omega, ?_⟩
  intro x hx z hz xz
  apply (cover x (incl hx) z (incl hz) xz).resolve_right
  intro e
  rcases mem_insert.mp hx with rfl | hxy <;> rcases mem_insert.mp hz with rfl | hzy
  · exact xz rfl
  · exact miss z hzy e.symm
  · exact miss x hxy e
  · exact noG (Insertion.double_insertion_cycle (by decide : 3 ≤ 3) ds cl sub ns (by omega) cross hw hxy hzy e)

namespace Insertion

/-- Maximum independence gives every exterior vertex a red attachment. -/
private lemma attachment (ind : ∀ u ∈ U, ∀ v ∈ U, ¬ R.Adj u v)
    (maxU : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R.Adj x y) → S.card ≤ U.card)
    {x : V} (hx : x ∉ U) : ∃ u ∈ U, R.Adj x u := by
  by_contra! miss
  have h : (insert x U).card ≤ U.card := by
    apply maxU
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl | au <;> rcases mem_insert.mp hb with rfl | bu
    · exact e.ne rfl
    · exact miss b bu e
    · exact miss a au e.symm
    · exact ind _ au _ bu e
  rw [card_insert_of_notMem hx] at h
  omega

/-- Distinct attachments at different vertices of K give a cycle via the
prescribed segment in A ∪ U. Thus all attachment sets are the same singleton. -/
theorem common_red_attachment (hk : 3 ≤ k) (noR : ¬ cycleGraph (2 * k + 1) ⊑ R)
    (ds : Disjoint (A ∪ U) K) (nk : 2 ≤ K.card)
    (red : ∀ x ∈ K, ∀ z ∈ K, x ≠ z → R.Adj x z)
    (ind : ∀ u ∈ U, ∀ v ∈ U, ¬ R.Adj u v)
    (maxU : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R.Adj x y) → S.card ≤ U.card)
    (path : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → C11Stability.CorePath.Segment R (A ∪ U) (2*k-1) u v) :
    ∃ u ∈ U, ∀ x ∈ K, ∀ v ∈ U, R.Adj x v ↔ v = u := by
  have attached (x) (hx : x ∈ K) : ∃ u ∈ U, R.Adj x u :=
    attachment ind maxU (fun h => disjoint_right.mp ds hx (mem_union_right _ h))
  have agree {x z u v : V} (hx : x ∈ K) (hz : z ∈ K) (ne : x ≠ z)
      (hu : u ∈ U) (hv : v ∈ U) (xu : R.Adj x u) (zv : R.Adj z v) : u = v := by
    by_contra uv
    have px := (path u hu v hv uv).prepend (disjoint_right.mp ds hx) xu
    have pz := px.prepend (fun h => (mem_insert.mp h).elim ne.symm (disjoint_right.mp ds hz))
      (red z hz x hx ne.symm)
    rw [show 2*k-1+1+1 = 2*k+1 by omega] at pz
    exact noR (pz.close (by omega) zv.symm)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp nk
  obtain ⟨u,hu,au⟩ := attached a ha
  have all (x) (hx : x ∈ K) : R.Adj x u := by
    by_cases xa : x = a
    · exact xa ▸ au
    obtain ⟨v,hv,xv⟩ := attached x hx
    exact (agree hx ha xa hv hu xv au) ▸ xv
  refine ⟨u,hu, fun x hx v hv => ⟨?_,fun e => e ▸ all x hx⟩⟩
  intro xv
  by_cases xa : x = a
  · exact agree hx hb (xa ▸ ab) hv hu xv (all b hb)
  exact agree hx ha xa hv hu xv au

end Insertion

/-- The exceptional red clique cannot coexist with the maximum independent set
and its prescribed paths. Adding the common neighbor exceeds the clique bound. -/
theorem tight_clique_conflict (hk : k = 3) (ds : Disjoint Q Y)
    (nq : Q.card = k + 1) (ny : Y.card = 2 * k - 1)
    (cl : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)
    (noG : ¬ cycleGraph (2 * k + 1) ⊑ G) (noR : ¬ cycleGraph (2 * k + 1) ⊑ R)
    (deg : ∀ x ∈ Y, k ≤ (Q.filter (G.Adj x)).card)
    (cover : ∀ x ∈ Q ∪ Y, ∀ z ∈ Q ∪ Y, x ≠ z → R.Adj x z ∨ G.Adj x z)
    (sep : Disjoint (A ∪ U) (Q ∪ Y))
    (ind : ∀ u ∈ U, ∀ v ∈ U, ¬ R.Adj u v)
    (maxU : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R.Adj x y) → S.card ≤ U.card)
    (path : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → C11Stability.CorePath.Segment R (A ∪ U) (2*k-1) u v) :
    False := by
  obtain ⟨K,sub,nk,red⟩ := tight_red_clique hk ds nq ny cl noG deg cover
  obtain ⟨u,hu,same⟩ := Insertion.common_red_attachment (by omega) noR (sep.mono_right sub)
    (by omega) red ind maxU path
  have fresh : u ∉ K := disjoint_left.mp (sep.mono_right sub) (mem_union_right _ hu)
  have big : (insert u K).card ≤ 2*k := by
    apply C11Stability.clique_bound (by omega) noR
    intro x hx z hz ne
    rcases mem_insert.mp hx with rfl | xk <;> rcases mem_insert.mp hz with rfl | zk
    · exact (ne rfl).elim
    · exact ((same _ zk _ hu).mpr rfl).symm
    · exact (same _ xk _ hu).mpr rfl
    · exact red _ xk _ zk ne
  rw [card_insert_of_notMem fresh,nk] at big
  omega

lemma critical : Critical V 3 := by
  intro R G Q Y A U t nq ny qy cl ng nr len high cov ds ind maxU path
  rcases len with e | e <;> subst t
  · obtain ⟨K,_,nk,red⟩ := tight_red_clique rfl qy nq ny cl ng high cov
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < K.card by omega)
    exact nr ((C11Stability.CorePath.clique_segment (n := 5) (by decide) (by omega)
      red hu hv ne).close (by decide) (red v hv u hu ne.symm))
  · exact tight_clique_conflict rfl qy nq ny cl ng nr high cov ds ind maxU path

end Seven

end OffDiagOdd.Bridge
