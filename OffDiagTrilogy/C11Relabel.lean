module

public import OffDiagTrilogy.C11MaskChecks

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Local
open Cert
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f g : Fin n → V}
  {A T : Lab} {x y : V}

def perm (n : ℕ) (p : ℕ × Bool) (i : Fin n) : Fin n :=
  ⟨turn n p i.val, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def good (n : ℕ) (p : ℕ × Bool) : Prop :=
  (∀ i j : Fin n, perm n p i = perm n p j → i = j) ∧
  (∀ i : Fin n, step (perm n p i) = perm n p (step i) ∨
    step (perm n p (step i)) = perm n p i)

instance (n : ℕ) (p : ℕ × Bool) : Decidable (good n p) := by unfold good; infer_instance

theorem perm_good (hn : n = 13 ∨ n = 15) (p : ℕ × Bool) (hp : p ∈ turns n) :
    good n p := by
  rcases hn with rfl | rfl
  · exact (by decide +kernel : ∀ p ∈ turns 13, good 13 p) p hp
  · exact (by decide +kernel : ∀ p ∈ turns 15, good 15 p) p hp

theorem relabel (c : Cyc G S f) (hn : n = 13 ∨ n = 15)
    (ht : T.toFinset = mask G f x) (h : hit n T A = true) :
    ∃ g : Fin n → V, Cyc G S g ∧ verts g = verts f ∧ A.toFinset = mask G g x := by
  simp only [hit,Bool.and_eq_true] at h
  obtain ⟨p,hp,hfit⟩ := List.any_eq_true.mp h.2
  obtain ⟨inj,adj⟩ := perm_good hn p hp
  let g := f ∘ perm n p
  have cg : Cyc G S g := by
    refine ⟨c.inj.comp inj, fun _ => c.mem _, fun i => ?_⟩
    unfold g
    simp only [Function.comp_apply]
    rcases adj i with he|he
    · rw [← he]; exact c.adj _
    · rw [← he]; exact (c.adj _).symm
  refine ⟨g,cg,eq_of_subset_of_card_le ?_ (by rw [vc c.inj,vc cg.inj]),?_⟩
  · exact image_subset_iff.mpr fun i _ => vm _ _
  · simp only [fits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, beq_iff_eq] at hfit
    ext i
    by_cases hi : i < n
    · have iff : i ∈ A ↔ turn n p i ∈ T := by
        simp only [← List.contains_iff_mem,hfit.2 i hi]
      rw [List.mem_toFinset,iff,← List.mem_toFinset,ht,mem_mask,mem_mask]
      exact ⟨fun ⟨_,e⟩ => ⟨hi,e⟩,fun ⟨_,e⟩ => ⟨(perm n p ⟨i,hi⟩).isLt,e⟩⟩
    · rw [List.mem_toFinset,mem_mask]
      exact ⟨fun ha => (hi (hfit.1 i ha)).elim,fun ⟨he,_⟩ => (hi he).elim⟩

/-- Reordering the rim preserves equality of neighbourhoods as sets of vertices. -/
theorem mask_equiv (_c : Cyc G S f) :
    mask G f x = mask G f y ↔ (verts f).filter (G.Adj x) = (verts f).filter (G.Adj y) := by
  have at_i (v : V) (i : Fin n) : i.val ∈ mask G f v ↔ G.Adj v (f i) := by
    rw [mem_mask]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.isLt,h⟩⟩
  constructor
  · intro e
    ext z
    simp only [mem_filter]
    by_cases hz : z ∈ verts f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      rw [← at_i, ← at_i, e]
    · simp [hz]
  · intro e
    ext i
    rw [mem_mask,mem_mask]
    have h (hi : i < n) := Finset.ext_iff.mp e (f ⟨i,hi⟩)
    simp only [mem_filter,vm,true_and] at h
    exact exists_congr h

lemma single (hx : x ∈ S \ verts f) (he : A.toFinset = mask G f x) :
    Copies G S f [x] A := by
  exact ⟨by simp,fun z hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨hx,he⟩⟩

theorem large_of_check {R : List Row} (hn : n = 13 ∨ n = 15)
    (checked : largeValid n R = true) (c : Cyc G S f) (no : Shorter G S n)
    (hx : x ∈ S \ verts f) (big : 5 ≤ deg G (verts f) x)
    (hy : y ∈ S \ verts f) (ne : y ≠ x) : deg G (verts f) y ≤ 2 := by
  simp only [largeValid,Bool.and_eq_true] at checked
  obtain ⟨cover,all⟩ := checked
  obtain ⟨T,nd,ht,h⟩ := explore_mask c hx no cover
  have sz : 5 ≤ T.length := by
    rw [← mask_card c, ← ht, List.toFinset_card_of_nodup nd] at big
    exact big
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨r,hr,hit⟩ := List.any_eq_true.mp (h.resolve_left (Nat.not_lt.mpr sz))
  obtain ⟨g,cg,vg,ma⟩ := relabel c hn ht hit
  have w := List.all_eq_true.mp all r hr
  simp only [bigCheck,Bool.and_eq_true] at w
  obtain ⟨ok,run⟩ := w
  rw [← vg] at hx hy ⊢
  obtain ⟨U,ud,hu,q⟩ := explore_other cg no (single hx ma) hy (by simp [ne]) ok run
  rw [← mask_card cg, ← hu, List.toFinset_card_of_nodup ud]
  exact of_decide_eq_true q

end C11Extremal.Local
