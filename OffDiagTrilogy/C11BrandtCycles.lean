module

public import OffDiagTrilogy.C11CertMasks
public import OffDiagTrilogy.C11Tables

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Brandt
open Cert
set_option maxHeartbeats 1800000

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}

abbrev Gap (G : Graph) (S : VS) (n : ℕ) := ∀ k, 11 ≤ k → k < n → ¬ HasC G S k

omit [DecidableRel G.Adj] in
lemma chord_arc (c : Cyc G S f) (i : Fin n) (d : ℕ) (hd : d < n)
    (ha : G.Adj (f i) (f (i + ⟨d,hd⟩))) : HasC G S (d+1) := by
  let g : Fin (d+1) → V := fun j => f (i + ⟨j.val,by omega⟩)
  refine ⟨g, ?_, fun _ => c.mem _, ?_⟩
  · intro a b he
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (add_left_cancel (c.inj he)))
  intro j
  have hv := step_val j
  by_cases h : j.val < d
  · apply rim_shift c
    simp only [hv, if_pos (show j.val+1 < d+1 by omega)]
  · have hj : j.val = d := by omega
    have hz : (step j).val = 0 := by rw [hv,if_neg (by omega)]
    have hi : i + (⟨0,by omega⟩ : Fin n) = i := by
      apply Fin.ext
      simp [Fin.add_def,Nat.mod_eq_of_lt i.isLt]
    simpa [g,hj,hz,hi] using ha.symm

lemma cut_half (c : Cyc G S f) (lo : 12 ≤ n) (gap : Gap G S n)
    {x : V} (hx : x ∈ S \ verts f) : deg G (verts f) x ≤ n/2 := by
  let D := univ.filter fun i : Fin n => G.Adj x (f i)
  let g := fun i : Fin n => i + (⟨9,by omega⟩ : Fin n)
  have inj : Function.Injective g := fun _ _ h => add_right_cancel h
  have dis : Disjoint D (D.image g) := by
    rw [Finset.disjoint_left]
    rintro _ hj hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact gap 11 le_rfl (by omega) (exterior_arc c hx i 9 (by omega)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h := card_le_univ (D ∪ D.image g)
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,Fintype.card_fin] at h
  rw [verts, deg_image G _ c.inj]
  change D.card ≤ _
  omega

lemma cycle_deg (c : Cyc G S f) (lo : 14 ≤ n) (gap : Gap G S n) (i : Fin n) :
    deg G (verts f) (f i) ≤ 2 + (19-n) := by
  rw [verts, deg_image G _ c.inj]
  let g := fun j : Fin n => (j.val+n-i.val)%n
  have inv (j : Fin n) : i + (⟨g j,Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
    apply Fin.ext
    simp only [Fin.add_def,g,Nat.add_mod_mod]
    rw [show i.val+(j.val+n-i.val)=j.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
  have ginj : Function.Injective g := by
    intro j l h
    exact (inv j).symm.trans (by simp only [h]; exact inv l)
  let D := univ.filter fun j : Fin n => G.Adj (f i) (f j)
  have sub : D.image g ⊆ insert 1 (insert (n-1) (Icc (n-9) 9)) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hadj := (mem_filter.mp hj).2
    have gl : g j < n := Nat.mod_lt _ (by omega)
    have hg0 : g j ≠ 0 := by
      intro eq
      have e := inv j
      apply hadj.ne
      apply congrArg f
      apply Fin.ext
      have := congrArg Fin.val e
      simp only [Fin.add_def,eq,add_zero,Nat.mod_eq_of_lt i.isLt] at this
      exact this
    have low : 10 ≤ g j → g j = n-1 := by
      intro h
      by_contra hn
      exact gap (g j+1) (by omega) (by omega) (chord_arc c i _ gl (by rwa [inv]))
    have high : 2 ≤ g j → n-9 ≤ g j := by
      intro h
      by_contra hn
      have eq : j + (⟨n-g j,by omega⟩ : Fin n) = i := by
        apply Fin.ext
        change (j.val + (n - ((j.val+n-i.val)%n)))%n = i.val
        by_cases hij : j.val < i.val
        · rw [Nat.mod_eq_of_lt (show j.val+n-i.val < n by omega),
            show j.val+(n-(j.val+n-i.val))=i.val by omega, Nat.mod_eq_of_lt i.isLt]
        · rw [show j.val+n-i.val = j.val-i.val+n by omega,Nat.add_mod_right,
            Nat.mod_eq_of_lt (show j.val-i.val < n by omega),
            show j.val+(n-(j.val-i.val)) = i.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      exact gap (n-g j+1) (by omega) (by omega) (chord_arc c j _ (by omega) (by rw [eq]; exact hadj.symm))
    simp only [mem_insert,mem_Icc]
    omega
  have h := card_le_card sub
  rw [card_image_of_injective _ ginj] at h
  have h1 := card_insert_le 1 (insert (n-1) (Icc (n-9) 9))
  have h2 := card_insert_le (n-1) (Icc (n-9) 9)
  rw [Nat.card_Icc] at h2
  change D.card ≤ _
  omega

private def allow14 (i j : ℕ) : Bool :=
  !(3 ≤ j-i && j-i ≤ 5) && !(9 ≤ j-i && j-i ≤ 11)

lemma cut_four {f : Fin 14 → V} (c : Cyc G S f) (gap : Gap G S 14)
    {x : V} (hx : x ∈ S \ verts f) : deg G (verts f) x ≤ 4 := by
  have pairs : ∀ i ∈ mask G f x, ∀ j ∈ mask G f x, i < j → allow14 i j = true := by
    intro i hi j hj lt
    obtain ⟨hi,ha⟩ := mem_mask.mp hi
    obtain ⟨hj,hb⟩ := mem_mask.mp hj
    have one : ¬ (3 ≤ j-i ∧ j-i ≤ 5) := by
      intro h
      have eq : (⟨j,hj⟩ : Fin 14) + ⟨14-(j-i),by omega⟩ = ⟨i,hi⟩ := by
        apply Fin.ext
        change (j + (14-(j-i))) % 14 = _
        rw [show j + (14-(j-i)) = i+14 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
      exact gap _ (by omega : 11 ≤ 14-(j-i)+2) (by omega)
        (exterior_arc c hx _ _ (by omega) hb (by rw [eq]; exact ha))
    have two : ¬ (9 ≤ j-i ∧ j-i ≤ 11) := by
      intro h
      have eq : (⟨i,hi⟩ : Fin 14) + ⟨j-i,by omega⟩ = ⟨j,hj⟩ := by
        apply Fin.ext
        change (i + (j-i)) % 14 = _
        rw [show i+(j-i) = j by omega,Nat.mod_eq_of_lt hj]
      exact gap _ (by omega : 11 ≤ j-i+2) (by omega)
        (exterior_arc c hx _ _ (by omega) ha (by rw [eq]; exact hb))
    simp [allow14]; omega
  have ok : explore allow14 (fun T => T.length ≤ 4) [] (List.range 14) = true := by decide +kernel
  obtain ⟨T,hd,he,h⟩ := explore_sound pairs (by simp) (by simp)
    (fun i hi => .inr (List.mem_range.mpr (mem_mask.mp hi).choose)) (by simp)
    List.pairwise_lt_range ok
  rw [← mask_card c x, ← he, List.toFinset_card_of_nodup hd]
  exact of_decide_eq_true h

end C11Extremal.Brandt
