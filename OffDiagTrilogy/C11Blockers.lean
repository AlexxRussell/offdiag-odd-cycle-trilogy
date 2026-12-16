module

public import OffDiagTrilogy.C11CertCycle
public import OffDiagTrilogy.C11CertMasks

@[expose] public section

/-! Each forbidden pair comes with a simple cycle in a small labelled subgraph.
The initial positions label the rim. The next position has neighbourhood B,
and all further positions have neighbourhood A. -/
open SimpleGraph Finset
namespace C11Extremal
open Cert
namespace Local
set_option maxHeartbeats 1600000

abbrev Block := ℕ × ℕ × List ℕ
abbrev Lab := List ℕ
abbrev Shorter (G : Graph) (S : VS) (n : ℕ) :=
  ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k

def model (n : ℕ) (A B : Lab) (a b i j : ℕ) : Bool :=
  if i < n then
    if j < n then
      (i+1)%n == j || (j+1)%n == i || (i == a && j == b) || (j == a && i == b)
    else (if j == n then B else A).contains i
  else j < n && (if i == n then B else A).contains j

def blocked (D : List Block) (i j : ℕ) : Bool :=
  D.any fun p => (i == p.1 && j == p.2.1) || (j == p.1 && i == p.2.1)

def pairsOK (n q : ℕ) (A : Lab) (D : List Block) : Bool :=
  D.all fun p => checkCycle n (n+q+1) (model n A [p.1,p.2.1] n n) p.2.2

def chordsOK (n : ℕ) (A : Lab) (D : List Block) : Bool :=
  D.all fun p => checkCycle n (n+3) (model n A A p.1 p.2.1) p.2.2

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}
  {A B : Lab} {D : List Block} {L : List V} {x y : V} {i j : ℕ}

def Copies (G : Graph) [DecidableRel G.Adj] (S : VS) {n : ℕ} (f : Fin n → V)
    (L : List V) (A : Lab) : Prop :=
  L.Nodup ∧ ∀ x ∈ L, x ∈ S \ verts f ∧ A.toFinset = mask G f x

def atLabel (f : Fin n → V) (L : List V) (i : ℕ) : V :=
  if h : i < n then f ⟨i,h⟩ else L[i-n]?.getD 0

private theorem atLab_lt (hi : i < n) : atLabel f L i = f ⟨i,hi⟩ := dif_pos hi

private theorem atLab_ge (hi : n ≤ i) (hl : i < n+L.length) :
    atLabel f L i = L[i-n]'(by omega) := by
  simp [atLabel, Nat.not_lt.mpr hi, List.getElem?_eq_getElem (show i-n < L.length by omega)]

private theorem model_sound (c : Cyc G S f) (no : Shorter G S n)
    (nd : L.Nodup) (outside : ∀ x ∈ L, x ∈ S \ verts f)
    (neigh : ∀ i, ∀ hi : i < L.length, (if i = 0 then B else A).toFinset ⊆ mask G f L[i])
    (extra : ∀ ha : i < n, ∀ hb : j < n, G.Adj (f ⟨i,ha⟩) (f ⟨j,hb⟩))
    {p : Lab} (ok : checkCycle n (n+L.length) (model n A B i j) p = true) : False := by
  have hx (k : ℕ) (hk : n ≤ k) (hl : k < n+L.length) :
      atLabel f L k ∈ S \ verts f := by
    rw [atLab_ge hk hl]
    exact outside _ (List.getElem_mem _)
  have edge (u v : ℕ) (hu : u < n) (hv : n ≤ v) (hl : v < n+L.length)
      (e : (if v = n then B else A).contains u = true) :
      G.Adj (atLabel f L v) (atLabel f L u) := by
    rw [atLab_lt hu, atLab_ge hv hl]
    have m := neigh (v-n) (by omega)
    simp only [show v-n = 0 ↔ v = n by omega] at m
    exact (mem_mask.mp (m (List.mem_toFinset.mpr (List.contains_iff_mem.mp e)))).choose_spec
  refine checkCycle_sound (atLabel f L) ?_ ?_ ?_ no ok
  · intro u hu v hv h
    by_cases p : u < n <;> by_cases q : v < n
    · rw [atLab_lt p, atLab_lt q] at h
      exact congrArg Fin.val (c.inj h)
    · apply False.elim
      apply (mem_sdiff.mp (hx v (by omega) hv)).2
      rw [← h, atLab_lt p]
      exact vm _ _
    · apply False.elim
      apply (mem_sdiff.mp (hx u (by omega) hu)).2
      rw [h, atLab_lt q]
      exact vm _ _
    · rw [atLab_ge (by omega) hu, atLab_ge (by omega) hv] at h
      have eq : (⟨u-n,by omega⟩ : Fin L.length) = ⟨v-n,by omega⟩ :=
        List.nodup_iff_injective_get.mp nd h
      have := congrArg Fin.val eq
      dsimp at this
      omega
  · intro u hu
    by_cases p : u < n
    · rw [atLab_lt p]; exact c.mem _
    · exact (mem_sdiff.mp (hx u (by omega) hu)).1
  · intro u hu v hv e
    by_cases p : u < n <;> by_cases q : v < n
    · simp only [model, p, q, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
      rw [atLab_lt p, atLab_lt q]
      rcases e with ((e|e)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
      · rw [← show step (⟨u,p⟩ : Fin n) = ⟨v,q⟩ from Fin.ext e]; exact c.adj _
      · rw [← show step (⟨v,q⟩ : Fin n) = ⟨u,p⟩ from Fin.ext e]; exact (c.adj _).symm
      · exact extra _ _
      · exact (extra _ _).symm
    · exact (edge u v p (by omega) hv (by simpa [model,p,q] using e)).symm
    · exact edge v u q (by omega) hu (by simpa [model,p,q] using e)
    · simp [model,p,q] at e

theorem pair_sound (c : Cyc G S f) (no : Shorter G S n)
    (cp : Copies G S f L A) (hy : y ∈ S \ verts f) (yn : y ∉ L)
    (ok : pairsOK n L.length A D = true)
    (hi : i ∈ mask G f y) (hj : j ∈ mask G f y) :
    blocked D i j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨a,b,p⟩,hp,he⟩ := List.any_eq_true.mp h
  have e : [a,b].toFinset ⊆ mask G f y := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Finset.insert_subset_iff,hi,hj]
  have w := List.all_eq_true.mp ok _ hp
  apply model_sound (L := y::L) (A := A) (B := [a,b]) (i := n) (j := n) (p := p)
    c no (List.nodup_cons.mpr ⟨yn,cp.1⟩) _ _ (fun h => (Nat.lt_irrefl n h).elim)
  · simpa only [List.length_cons,Nat.add_assoc] using w
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact hy
    · exact (cp.2 _ h).1
  · intro k hk
    cases k with
    | zero => exact e
    | succ a => exact (cp.2 _ (List.getElem_mem (l := L) (n := a) (by simpa using hk))).2.subset

theorem chord_sound (c : Cyc G S f) (no : Shorter G S n)
    (cp : Copies G S f L A) (len : L.length = 3) (ok : chordsOK n A D = true)
    (i j : Fin n) (adj : G.Adj (f i) (f j)) : blocked D i.val j.val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨a,b,p⟩,hp,he⟩ := List.any_eq_true.mp h
  have w := List.all_eq_true.mp ok _ hp
  refine model_sound (L := L) (A := A) (B := A) (i := a) (j := b) (p := p)
    c no cp.1 (fun _ h => (cp.2 _ h).1) ?_ ?_ (by rw [len]; exact w)
  · intro k hk
    rw [ite_self]
    exact (cp.2 _ (List.getElem_mem hk)).2.subset
  · intro ha hb
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact adj
    · exact adj.symm

theorem explore_other {P : Lab → Bool} (c : Cyc G S f) (no : Shorter G S n)
    (cp : Copies G S f L A) (hy : y ∈ S \ verts f) (yn : y ∉ L)
    (ok : pairsOK n L.length A D = true)
    (run : explore (fun i j => !(blocked D i j)) P [] (List.range n) = true) :
    ∃ T : Lab, T.Nodup ∧ T.toFinset = mask G f y ∧ P T = true :=
  explore_sound (fun _ hi _ hj _ => by simp [pair_sound c no cp hy yn ok hi hj])
    (by simp) (by simp) (fun i hi => .inr (List.mem_range.mpr (mem_mask.mp hi).choose))
    (by simp) List.pairwise_lt_range run

end Local
end C11Extremal
