module

public import OffDiagTrilogy.C11CertBase

@[expose] public section

/-! Replay explicit forbidden cycles over a bounded labelling of the ambient graph. -/
open SimpleGraph Finset
namespace C11Extremal.Cert

def links (N : ℕ) (adj : ℕ → ℕ → Bool) (a : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | v :: vs, seen => v < N && !(seen.testBit v) &&
    match vs with
    | [] => adj v a
    | w :: _ => adj v w && links N adj a vs (seen ||| (1 <<< v))

def checkCycle (n N : ℕ) (adj : ℕ → ℕ → Bool) (L : List ℕ) : Bool :=
  11 ≤ L.length && L.length < n && L.length % 2 == 1 && links N adj L.head! L 0

private theorem links_spec {N : ℕ} {adj : ℕ → ℕ → Bool} {a : ℕ} (L : List ℕ) (seen : ℕ)
    (h : links N adj a L seen = true) :
    L.Nodup ∧ (∀ v ∈ L, v < N ∧ seen.testBit v = false) ∧
      ∀ i, ∀ hi : i < L.length, adj L[i] (L[i + 1]?.getD a) = true := by
  induction L generalizing seen with
  | nil => simp [links] at h
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp [links] at h
      exact ⟨by simp, by simpa using h.1, by simpa using h.2⟩
    | cons w ws =>
      rw [links] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have hs := ih (seen ||| (1 <<< v)) h.2.2
      refine ⟨List.nodup_cons.mpr ⟨?_,hs.1⟩, ?_, ?_⟩
      · intro hv
        have ht := (hs.2.1 _ hv).2
        simp [Nat.testBit_or, Nat.testBit_shiftLeft] at ht
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h.1
        have ht := hs.2.1 _ hu
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at ht
        exact ⟨ht.1, ht.2.1⟩
      · intro i hi
        cases i with
        | zero => exact h.2.1
        | succ j => simpa only [List.getElem_cons_succ, List.getElem?_cons_succ]
            using hs.2.2 j (by simpa using hi)

theorem checkCycle_sound {n N : ℕ} {adj : ℕ → ℕ → Bool} {L : List ℕ}
    {G : Graph} {S : VS} (f : ℕ → V)
    (inj : ∀ i < N, ∀ j < N, f i = f j → i = j)
    (mem : ∀ i < N, f i ∈ S)
    (edges : ∀ i < N, ∀ j < N, adj i j = true → G.Adj (f i) (f j))
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k)
    (ok : checkCycle n N adj L = true) : False := by
  simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  have hs := links_spec L 0 ok.2
  have lb (i : Fin L.length) : L[i.val] < N := (hs.2.1 _ (List.getElem_mem _)).1
  apply no L.length ok.1.1.1 ok.1.1.2 ok.1.2
  refine ⟨fun i => f L[i.val], ?_, fun i => mem _ (lb i), ?_⟩
  · intro i j h
    exact List.nodup_iff_injective_get.mp hs.1 (inj _ (lb i) _ (lb j) h)
  · intro i
    apply edges _ (lb i) _ (lb (step i))
    have hv : L[(step i).val] = L[i.val + 1]?.getD L.head! := by
      by_cases h : i.val + 1 < L.length
      · simp [step, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h]
      · have he : i.val + 1 = L.length := by omega
        have hL : L ≠ [] := by intro hc; simp [hc] at ok
        simp [step, he]
        cases L with
        | nil => contradiction
        | cons => rfl
    rw [hv]
    exact hs.2.2 i i.isLt

end C11Extremal.Cert
