module

public import OffDiagTrilogy.C11PathFamilies

@[expose] public section

/-!
# Avoiding up to four missing cross edges

Count incidences of missing edges with a family of paths. When two
interior edges are missing, move the row of one and the column of the
other away from the endpoints and use the reduced family.
-/

open Finset
namespace C11Extremal.SeedPaths

/-- A simple alternating path which avoids every edge in M. -/
def Avoids (k : ℕ) (t : Vertex) (M : Finset Edge) : Prop :=
  ∃ p : Seq k, p 0 = L 0 ∧ p (Fin.last k) = t ∧ Function.Injective p ∧
    ∀ i, ∃ e ∉ M, step p i = some e

variable {k n : ℕ} {t : Vertex} {w : Edge → ℕ} {M : Finset Edge}

private lemma count_incidence (ps : List (Seq k)) (M : Finset Edge) :
    (ps.map (fun p => ∑ e ∈ M, (if uses p e then 1 else 0))).sum =
      ∑ e ∈ M, ps.countP (fun p => uses p e) := by
  induction ps with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [List.countP_cons]
    cases uses a e <;> simp [Nat.add_comm]

theorem Family.avoids (h : Family k t w n) (hbudget : ∑ e ∈ M, w e < n) :
    Avoids k t M := by
  obtain ⟨ps, rfl, hvalid, hw⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq] at hvalid
  by_contra hbad
  have hhit : ∀ p ∈ ps, ∃ e ∈ M, uses p e = true := by
    intro p hp
    obtain ⟨h0, ht, hinj, hstep⟩ := hvalid p hp
    by_contra hh
    apply hbad
    refine ⟨p, h0, ht, fun {_ _} h => hinj _ _ h, ?_⟩
    intro i
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hstep i)
    exact ⟨e, fun hm => hh ⟨e, hm, decide_eq_true ⟨i, he⟩⟩, he⟩
  have hl : ps.length ≤ (ps.map (fun p => ∑ e ∈ M, (if uses p e then 1 else 0))).sum := by
    rw [← List.length_map (f := fun p : Seq k => ∑ e ∈ M, (if uses p e then 1 else 0 : ℕ))]
    apply List.length_le_sum_of_one_le
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, hu⟩ := hhit p hp
    have hle := single_le_sum (f := fun f => if uses p f then 1 else 0)
      (fun _ _ => Nat.zero_le _) he
    simpa only [hu, ↓reduceIte] using hle
  rw [count_incidence] at hl
  exact (not_lt_of_ge (hl.trans (sum_le_sum (fun e _ => hw e)))) hbudget

private lemma link_map (σ τ : Idx ≃ Idx) (a b : Vertex) :
    link ((σ.sumCongr τ) a) ((σ.sumCongr τ) b) =
    (link a b).map (σ.prodCongr τ) := by
  cases a <;> cases b <;> rfl

/-- Transport back along independent row and column permutations fixing the endpoints. -/
theorem Avoids.transport (σ τ : Idx ≃ Idx)
    (h0 : (σ.sumCongr τ) (L 0) = L 0) (ht : (σ.sumCongr τ) t = t)
    (h : Avoids k t (M.image (σ.prodCongr τ))) : Avoids k t M := by
  obtain ⟨p, hp0, hpt, hpi, hstep⟩ := h
  let ρ := σ.sumCongr τ
  refine ⟨ρ.symm ∘ p, ?_, ?_, ρ.symm.injective.comp hpi, ?_⟩
  · exact ρ.symm_apply_eq.mpr (hp0.trans h0.symm)
  · exact ρ.symm_apply_eq.mpr (hpt.trans ht.symm)
  · intro i
    obtain ⟨e, he, hg⟩ := hstep i
    refine ⟨(σ.prodCongr τ).symm e, ?_, ?_⟩
    · intro hm
      exact he (mem_image.mpr ⟨_, hm, Equiv.apply_symm_apply _ _⟩)
    · change link ((σ.symm.sumCongr τ.symm) (p i.castSucc))
        ((σ.symm.sumCongr τ.symm) (p i.succ)) = _
      unfold step at hg
      rw [link_map, hg]
      rfl

private lemma short_family (h : Family k t (fun _ => 1) 5) (hm : M.card ≤ 4) :
    Avoids k t M :=
  h.avoids (by simpa using Nat.lt_succ_of_le hm)

/-- With two interior holes, choose permutations eliminating one by row and the other
by column. After removing those holes the remaining ones cost at most twice m. -/
private lemma two_internal {m : ℕ} (h : Family k t (reduced m) n)
    (hn : 2 * m < n) (ht : t = L 1 ∨ t = R 0) (hm : M.card ≤ 4)
    (hi : 1 < (M.filter (Internal t)).card) : Avoids k t M := by
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp hi
  obtain ⟨heM, he0, heL, _⟩ := mem_filter.mp he
  obtain ⟨hfM, _, _, hfR⟩ := mem_filter.mp hf
  let σ := Equiv.swap e.1 (5 : Idx)
  let τ := Equiv.swap f.2 (5 : Idx)
  apply Avoids.transport σ τ
  · exact congrArg L (Equiv.swap_apply_of_ne_of_ne he0.symm (by decide))
  · rcases ht with rfl | rfl
    · have hne : (1 : Idx) ≠ e.1 := fun h => heL (congrArg L h.symm)
      exact congrArg L (Equiv.swap_apply_of_ne_of_ne hne (by decide))
    · have hne : (0 : Idx) ≠ f.2 := fun h => hfR (congrArg R h.symm)
      exact congrArg R (Equiv.swap_apply_of_ne_of_ne hne (by decide))
  apply h.avoids
  rw [sum_image (σ.prodCongr τ).injective.injOn]
  have hf' : f ∈ M.erase e := mem_erase.mpr ⟨hef.symm, hfM⟩
  have hcard : ((M.erase e).erase f).card ≤ 2 := by
    rw [card_erase_of_mem hf', card_erase_of_mem heM]
    omega
  have he' : reduced m ((σ.prodCongr τ) e) = 0 := by
    change (if σ e.1 = 5 ∨ τ e.2 = 5 then 0 else m) = 0
    rw [if_pos (Or.inl (Equiv.swap_apply_left _ _))]
  have hf'' : reduced m ((σ.prodCongr τ) f) = 0 := by
    change (if σ f.1 = 5 ∨ τ f.2 = 5 then 0 else m) = 0
    rw [if_pos (Or.inr (Equiv.swap_apply_left _ _))]
  rw [← sum_erase_add _ _ heM, ← sum_erase_add _ _ hf', he', hf'', add_zero, add_zero]
  refine lt_of_le_of_lt ?_ hn
  calc
    _ ≤ ∑ _ ∈ (M.erase e).erase f, m := sum_le_sum fun _ _ => by unfold reduced; split <;> simp
    _ ≤ 2 * m := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard

private lemma long_family {b m n' : ℕ}
    (h : Family k t (full t b) n) (hr : Family k t (reduced m) n')
    (hn : 4 * b + 1 < n) (hn' : 2 * m < n') (ht : t = L 1 ∨ t = R 0)
    (hm : M.card ≤ 4) : Avoids k t M := by
  by_cases hi : 1 < (M.filter (Internal t)).card
  · exact two_internal hr hn' ht hm hi
  apply h.avoids
  unfold full
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter]
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right b hm) (le_of_not_gt hi)) hn

theorem even_paths (hm : M.card ≤ 4) (h2 : 2 ≤ k) (h8 : k ≤ 8) (hk : Even k) :
    Avoids k (L 1) M := by
  obtain ⟨m, hm'⟩ := hk
  have h : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact short_family family2 hm
  · exact short_family family4 hm
  · exact short_family family6 hm
  · exact long_family family8 family8Red (by decide) (by decide) (.inl rfl) hm

theorem odd_paths (hm : M.card ≤ 4) (h3 : 3 ≤ k) (h9 : k ≤ 9) (hk : Odd k) :
    Avoids k (R 0) M := by
  obtain ⟨m, hm'⟩ := hk
  have h : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact short_family family3 hm
  · exact short_family family5 hm
  · exact short_family family7 hm
  · exact long_family family9 family9Red (by decide) (by decide) (.inr rfl) hm

end C11Extremal.SeedPaths
