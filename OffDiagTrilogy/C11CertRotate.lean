module

public import OffDiagTrilogy.C11CertEdges

@[expose] public section

/-! Orient a chord along its even arc. A shortest such arc can be placed at zero.
The choice only permutes the cyclic indexing, so all remaining chords are covered by
one of the four rooted search trees. -/

open SimpleGraph Finset
namespace C11Extremal.Cert
set_option maxHeartbeats 1500000

variable {G : Graph} {n : ℕ} {S : VS} {f : Fin n → V} {d : ℕ}

def Span (G : Graph) {n : ℕ} (f : Fin n → V) (d : ℕ) : Prop :=
  0 < d ∧ d % 2 = 0 ∧ ∃ hd : d + 1 < n, ∃ z : Fin n,
    G.Adj (f z) (f (z + ⟨d,by omega⟩))

theorem span_cycle (c : Cyc G S f) (s : Span G f d) : HasC G S (d+1) := by
  obtain ⟨h,_,hd,z,ha⟩ := s
  let g : Fin (d+1) → V := fun i => f (z + ⟨i.val,by omega⟩)
  refine ⟨g,?_,fun _ => c.mem _,?_⟩
  · intro i j hij
    have he := add_left_cancel (c.inj hij)
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)
  · intro i
    have hs := step_val i
    by_cases hi : i.val + 1 < d+1
    · exact rim_shift c z ⟨i.val,by omega⟩ ⟨(step i).val,by omega⟩
        (hs.trans (if_pos hi))
    · have hz : z + (⟨0,by omega⟩ : Fin n) = z := by
        apply Fin.ext
        simp [Fin.add_def,Nat.mod_eq_of_lt z.isLt]
      simpa [g,show i.val = d by omega,hs.trans (if_neg hi),hz] using ha.symm

theorem span_le (c : Cyc G S f) (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k)
    (s : Span G f d) : d ≤ 8 := by
  have H := span_cycle c s
  obtain ⟨_,he,hd,_⟩ := s
  by_contra! h
  exact no _ (by omega) hd (by omega) H

private theorem span_sorted (odd : n % 2 = 1) (a b : Fin n) (h : a < b)
    (ha : G.Adj (f a) (f b)) (hr : rim n a b = false) :
    Span G f (evenArc n a b) := by
  have h1 : a.val + 1 < b.val := by
    by_contra! le
    have he : a.val + 1 = b.val := by omega
    simp [rim,he,Nat.mod_eq_of_lt b.isLt] at hr
  have h2 : b.val - a.val + 1 < n := by
    by_contra! le
    have he : b.val + 1 = n := by omega
    have hz : a.val = 0 := by omega
    simp [rim,he,hz] at hr
  unfold evenArc
  split
  · refine ⟨by omega,by omega,by omega,a,?_⟩
    have he : a + (⟨b.val-a.val,by omega⟩ : Fin n) = b := by
      apply Fin.ext
      change (a.val + (b.val - a.val)) % n = b.val
      rw [show a.val + (b.val-a.val)=b.val by omega,Nat.mod_eq_of_lt b.isLt]
    rw [he]
    exact ha
  · refine ⟨by omega,by omega,by omega,b,?_⟩
    have he : b + (⟨n-(b.val-a.val),by omega⟩ : Fin n) = a := by
      apply Fin.ext
      change (b.val + (n-(b.val-a.val))) % n = a.val
      rw [show b.val + (n-(b.val-a.val))=a.val+n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    rw [he]
    exact ha.symm

theorem span_of_key [DecidableRel G.Adj] (odd : n % 2 = 1)
    {k : ℕ} (hk : k ∈ chords G f) :
    ∃ a b : Fin n, a < b ∧ key n a b = k ∧ Span G f (evenArc n a b) := by
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hk
  obtain ⟨ha,hr⟩ := mem_filter.mp hp
  have h : G.Adj (f a) (f b) := (mem_filter.mp ha).2
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ⟨a,b,hlt,rfl,span_sorted odd _ _ hlt h hr⟩
  · exact (h.ne rfl).elim
  · exact ⟨b,a,hgt,key_comm _ _ _,span_sorted odd _ _ hgt h.symm
      ((rim_comm _ _ _).trans hr)⟩

def rotate (f : Fin n → V) (z i : Fin n) : V := f (z+i)

theorem rotated_cycle (c : Cyc G S f) (z : Fin n) : Cyc G S (rotate f z) := by
  refine ⟨fun _ _ h => add_left_cancel (c.inj h), fun _ => c.mem _, ?_⟩
  intro i
  have he : z + step i = step (z+i) := by
    apply Fin.ext
    simp [step, Fin.add_def, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  unfold rotate
  rw [he]
  exact c.adj _

theorem rotated_verts (c : Cyc G S f) (z : Fin n) : verts (rotate f z) = verts f := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun i _ => vm _ _
  · rw [vc c.inj,vc (rotated_cycle c z).inj]

theorem span_of_rotated {z : Fin n} (s : Span G (rotate f z) d) : Span G f d := by
  obtain ⟨h,e,hd,i,ha⟩ := s
  exact ⟨h,e,hd,z+i,by simpa [rotate,add_assoc] using ha⟩

theorem root_mem [DecidableRel G.Adj] (hd : d + 1 < n) (hp : 0 < d) (he : d % 2 = 0)
    {z : Fin n} (ha : G.Adj (f z) (f (z + ⟨d,by omega⟩))) : d ∈ chords G (rotate f z) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨d,by omega⟩
  have hz : z + a = z := by
    apply Fin.ext
    simp [a,Fin.add_def,Nat.mod_eq_of_lt z.isLt]
  have hk : key n a b = d := by simp [key,a,b]
  rw [← hk, key_mem]
  refine ⟨by simpa only [rotate,hz] using ha,?_⟩
  have hn : 1 < n := by omega
  simp [rim,a,b,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hd,show 1 ≠ d by omega]

theorem covered_slots [DecidableRel G.Adj] (c : Cyc G S f) (odd : n % 2 = 1)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k)
    (minD : ∀ e, Span G f e → d ≤ e) {k : ℕ} (hk : k ∈ chords G f) :
    k ∈ available n d := by
  obtain ⟨a,b,hlt,rfl,s⟩ := span_of_key odd hk
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr a.isLt,
    List.mem_filterMap.mpr ⟨b,List.mem_range.mpr b.isLt,
      if_pos ⟨hlt,minD _ s,span_le c no s⟩⟩⟩

theorem chord_bound_of_covered
    (cover : ∀ n, 13 ≤ n → n ≤ 41 → n % 2 = 1 → ∀ d ∈ [2,4,6,8], Covered n d)
    (G : Graph) [DecidableRel G.Adj] : ChordBound G := by
  classical
  intro S n f c lo hi odd no
  by_cases h : ∃ d, Span G f d
  · let d := Nat.find h
    have s : Span G f d := Nat.find_spec h
    have h8 := span_le c no s
    obtain ⟨hp,he,hd,z,ha⟩ := s
    have hd' : d ∈ [2,4,6,8] := by simp; omega
    have cr := rotated_cycle c z
    have hc := rooted_sound (chords_safe cr no) (root_mem hd hp he ha)
      (fun _ hk => covered_slots cr odd no
        (fun _ ss => Nat.find_min' h (span_of_rotated ss)) hk) (cover n lo hi odd d hd')
    rw [← rotated_verts c z]
    exact (chord_count cr).trans (Nat.add_le_add_left hc _)
  · have he : chords G f = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨a,b,_,_,s⟩ := span_of_key odd hk
      exact h ⟨_,s⟩
    have h0 := chord_count c
    rw [he,card_empty] at h0
    omega

end C11Extremal.Cert
