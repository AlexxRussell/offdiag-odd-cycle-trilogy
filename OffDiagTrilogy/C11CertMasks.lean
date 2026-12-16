module

public import OffDiagTrilogy.C11CertBase

@[expose] public section

/-! A single exterior vertex. Positions are natural numbers in the interval [0,n).
Appending the exterior vertex to a rim arc of length d closes a cycle of length d+2. -/

open SimpleGraph Finset
namespace C11Extremal.Cert

set_option maxHeartbeats 1000000

def mask (G : Graph) [DecidableRel G.Adj] {n : ℕ} (f : Fin n → V) (x : V) : Finset ℕ :=
  ((univ.filter (fun i => G.Adj x (f i))).image Fin.val)

variable {G : Graph} {S : VS} {n : ℕ} {f : Fin n → V} {x : V}

theorem mask_card [DecidableRel G.Adj] (c : Cyc G S f) (x : V) :
    (mask G f x).card = deg G (verts f) x := by
  rw [mask, card_image_of_injective _ Fin.val_injective, verts, deg_image G f c.inj]

theorem mem_mask [DecidableRel G.Adj] {i : ℕ} :
    i ∈ mask G f x ↔ ∃ h : i < n, G.Adj x (f ⟨i,h⟩) := by
  simp [mask, Fin.exists_iff]

theorem step_val {m : ℕ} (i : Fin m) :
    (step i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  unfold step
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · have h : i.val + 1 = m := by omega
    simp [h]

theorem rim_shift (c : Cyc G S f) (z i j : Fin n) (hj : j.val = i.val + 1) :
    G.Adj (f (z + i)) (f (z + j)) := by
  have h : step (z + i) = z + j := by
    apply Fin.ext
    simp [step, Fin.add_def, hj, Nat.mod_add_mod, Nat.add_assoc]
  rw [← h]
  exact c.adj _

theorem exterior_arc (c : Cyc G S f) (hx : x ∈ S \ verts f) (z : Fin n)
    (d : ℕ) (hd : d < n) (ha : G.Adj x (f z))
    (hb : G.Adj x (f (z + ⟨d,hd⟩))) : HasC G S (d+2) := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
  have nx (i : Fin n) : x ≠ f i := by rintro rfl; exact hn (vm _ _)
  let g : Fin (d+2) → V := fun i =>
    if h : i.val ≤ d then f (z + ⟨i.val,by omega⟩) else x
  refine ⟨g,?_,?_,?_⟩
  · intro i j h
    unfold g at h
    split at h <;> split at h
    · have hij := add_left_cancel (c.inj h)
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
    · exact (nx _ h.symm).elim
    · exact (nx _ h).elim
    · exact Fin.ext (by omega)
  · intro i
    unfold g
    split
    · exact c.mem _
    · exact hm
  · intro i
    have hi := step_val i
    by_cases hl : i.val < d
    · have he : (step i).val = i.val + 1 := by rw [hi, if_pos (by omega)]
      rw [show g i = f (z + ⟨i.val, by omega⟩) from dif_pos (by omega),
        show g (step i) = f (z + ⟨(step i).val,by omega⟩) from dif_pos (by omega)]
      exact rim_shift c _ _ _ he
    by_cases he : i.val = d
    · have hs : (step i).val = d + 1 := by rw [hi, if_pos (by omega), he]
      simpa [g, he, hs] using hb.symm
    · have hs : (step i).val = 0 := by rw [hi, if_neg (by omega)]
      have hz : z + (⟨0,by omega⟩ : Fin n) = z := by
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt z.isLt]
      simpa [g, show ¬ i.val ≤ d by omega, hs, hz] using ha

def forbidden (n k : ℕ) : Bool := 11 ≤ k && k < n && k % 2 == 1

def allow (n i j : ℕ) : Bool :=
  !(forbidden n (j-i+2)) && !(forbidden n (n-(j-i)+2))

theorem mask_pair [DecidableRel G.Adj] (c : Cyc G S f) (hx : x ∈ S \ verts f)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k)
    {i j : ℕ} (hi : i ∈ mask G f x) (hj : j ∈ mask G f x) (h : i < j) :
    allow n i j = true := by
  obtain ⟨hi,ha⟩ := mem_mask.mp hi
  obtain ⟨hj,hb⟩ := mem_mask.mp hj
  have aux (a b : Fin n) (d : ℕ) (hd : d < n) (he : a + ⟨d,hd⟩ = b)
      (A : G.Adj x (f a)) (B : G.Adj x (f b)) : forbidden n (d+2) = false := by
    subst b
    apply Bool.eq_false_iff.mpr
    intro hf
    simp only [forbidden, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    exact no _ hf.1.1 hf.1.2 hf.2 (exterior_arc c hx a d hd A B)
  have hab : (⟨i,hi⟩ : Fin n) + ⟨j-i,by omega⟩ = ⟨j,hj⟩ := by
    apply Fin.ext
    change (i+(j-i)) % n = j
    rw [show i+(j-i)=j by omega, Nat.mod_eq_of_lt hj]
  have hba : (⟨j,hj⟩ : Fin n) + ⟨n-(j-i),by omega⟩ = ⟨i,hi⟩ := by
    apply Fin.ext
    change (j+(n-(j-i))) % n = i
    rw [show j+(n-(j-i))=i+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simp [allow, aux _ _ _ _ hab ha hb, aux _ _ _ _ hba hb ha]

/-- Include or skip the next label. The accumulated list is in reverse order. -/
def explore (ok : ℕ → ℕ → Bool) (P : List ℕ → Bool) (T : List ℕ) : List ℕ → Bool
  | [] => P T
  | i :: xs => explore ok P T xs &&
      (!(T.all (fun j => ok j i)) || explore ok P (i :: T) xs)

theorem explore_sound {ok : ℕ → ℕ → Bool} {P : List ℕ → Bool} {A : Finset ℕ}
    (pairs : ∀ i ∈ A, ∀ j ∈ A, i < j → ok i j = true)
    {T xs : List ℕ} (hT : T.Nodup) (hs : ∀ j ∈ T, j ∈ A)
    (hc : ∀ j ∈ A, j ∈ T ∨ j ∈ xs) (ho : ∀ i ∈ T, ∀ j ∈ xs, i < j)
    (hx : xs.Pairwise (· < ·)) (H : explore ok P T xs = true) :
    ∃ U : List ℕ, U.Nodup ∧ U.toFinset = A ∧ P U = true := by
  induction xs generalizing T with
  | nil =>
    refine ⟨T,hT,?_,H⟩
    ext i
    simp only [List.mem_toFinset]
    exact ⟨hs i, fun h => (hc i h).resolve_right (by simp)⟩
  | cons i xs ih =>
    rw [explore, Bool.and_eq_true] at H
    rw [List.pairwise_cons] at hx
    have hlt (j : ℕ) (hj : j ∈ T) : j < i := ho _ hj i (by simp)
    have htail (j : ℕ) (hj : j ∈ T) (k : ℕ) (hk : k ∈ xs) : j < k :=
      ho _ hj _ (List.mem_cons_of_mem i hk)
    by_cases h : i ∈ A
    · have check : (T.all fun j => ok j i) = true :=
        List.all_eq_true.mpr fun j hj => pairs _ (hs _ hj) _ h (hlt _ hj)
      have hr := H.2
      rw [check, Bool.not_true, Bool.false_or] at hr
      refine ih (List.nodup_cons.mpr ⟨fun hm => (hlt i hm).false,hT⟩)
        ?_ ?_ ?_ hx.2 hr
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h'
        · exact h
        · exact hs _ h'
      · intro j hj
        rcases hc j hj with ht | hl
        · exact .inl (List.mem_cons_of_mem i ht)
        rcases List.mem_cons.mp hl with rfl | h'
        · exact .inl (by simp)
        · exact .inr h'
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h'
        · exact hx.1
        · exact htail _ h'
    · refine ih hT hs ?_ htail hx.2 H.1
      intro j hj
      rcases hc j hj with ht | hl
      · exact .inl ht
      rcases List.mem_cons.mp hl with rfl | hr
      · contradiction
      · exact .inr hr

theorem explore_mask [DecidableRel G.Adj] {P : List ℕ → Bool}
    (c : Cyc G S f) (hx : x ∈ S \ verts f)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k)
    (ok : explore (allow n) P [] (List.range n) = true) :
    ∃ T : List ℕ, T.Nodup ∧ T.toFinset = mask G f x ∧ P T = true := by
  exact explore_sound (fun _ hi _ hj h => mask_pair c hx no hi hj h) (by simp) (by simp)
    (fun i hi => .inr (List.mem_range.mpr (mem_mask.mp hi).choose)) (by simp)
    (List.pairwise_lt_range) ok

end C11Extremal.Cert
