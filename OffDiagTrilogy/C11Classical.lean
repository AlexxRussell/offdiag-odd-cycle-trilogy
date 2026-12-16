module

public import OffDiagTrilogy.C11ExtremalDefs

@[expose] public section

/-! Separation and the precise cycle-theoretic inputs for the two extremal inductions. -/
open SimpleGraph Finset
namespace C11Extremal
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {G : Graph} [DecidableRel G.Adj] {S : VS}

abbrev TwoOn (G : Graph) (S : VS) := IsTwoConnected (G.comap (@Subtype.val V (· ∈ S)))

/-- A separator produces two smaller induced subgraphs overlapping in exactly one
vertex. This includes the disconnected case by the same reachability argument.
The counting argument adapts the cut split of SparseBranchB_Core. -/
theorem separate (hn : 3 ≤ S.card) (nc : ¬ TwoOn G S) :
    ∃ A ⊆ S, ∃ B ⊆ S, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A.card < S.card ∧ B.card < S.card ∧
      A.card + B.card - 1 = S.card ∧ edges G S = edges G A + edges G B := by
  let H : SimpleGraph S := G.comap Subtype.val
  obtain ⟨R,z,u,v,hu,uz,hv,vz,sep⟩ := reach_cut H (by rw [Fintype.card_coe]; omega) nc
  let T := (R.erase z).image Subtype.val
  let A := insert z.val T
  let B := S \ T
  have ts : T ⊆ S := image_subset_iff.mpr fun i _ => i.prop
  have za : z.val ∈ S := z.prop
  have zt : z.val ∉ T := by simp [T]
  have zb : z.val ∈ B := mem_sdiff.mpr ⟨za,zt⟩
  have eq : A = insert z.val T := rfl
  have sa : A ⊆ S := eq.symm ▸ insert_subset za ts
  have sb : B ⊆ S := sdiff_subset
  have va : v.val ∉ A := by simp [A,T,Subtype.val_injective.eq_iff,vz,hv]
  have no (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ B.erase z.val) : ¬ G.Adj a b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    let j : S := ⟨b,sb (mem_of_mem_erase hb)⟩
    have jz : j ≠ z := fun e => (mem_erase.mp hb).1 (congrArg Subtype.val e)
    intro ab
    have hj := (sep i (mem_of_mem_erase hi) j ab).resolve_right jz
    exact (mem_sdiff.mp (mem_of_mem_erase hb)).2
      (mem_image_of_mem Subtype.val (mem_erase.mpr ⟨jz,hj⟩))
  have va' : v.val ∈ B.erase z.val := mem_erase.mpr ⟨fun e => vz (Subtype.ext e),
    mem_sdiff.mpr ⟨v.prop,fun ht => va (eq.symm ▸ mem_insert_of_mem ht)⟩⟩
  have ut : u.val ∈ T := mem_image_of_mem _ (mem_erase.mpr ⟨uz,hu⟩)
  have sz : A.card = T.card + 1 := by rw [eq,card_insert_of_notMem zt]
  have sb' : B.card + T.card = S.card := card_sdiff_add_card_eq_card ts
  have ha := card_pos.mpr (show T.Nonempty from ⟨_,ut⟩)
  have hb := card_pos.mpr (show (B.erase z.val).Nonempty from ⟨_,va'⟩)
  rw [card_erase_of_mem zb] at hb
  refine ⟨A,sa,B,sb,by omega,by omega,by omega,by omega,by omega,?_⟩
  have p := split_sub G ts
  change edges G S = edges G T + edges G B + crossEdges G B T at p
  have a := erase_edges G (mem_insert_self z.val T)
  rw [erase_insert zt,show deg G (insert z.val T) z.val = deg G T z.val by simp [deg,filter_insert]] at a
  have l : crossEdges G B T = deg G T z.val := by
    rw [crossEdges_eq_sum_deg,sum_eq_single_of_mem _ zb]
    intro b hb ne
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w hw e =>
      no w hw b (mem_erase.mpr ⟨ne,hb⟩) e.symm)
  rw [eq]; omega

/-- Common induction over subsets. The supplied block bound can peel a vertex
or apply a cycle argument, with full induction available on every proper subset. -/
theorem block_induction (P : VS → Prop) (F : ℕ → ℕ) (N : ℕ)
    (her : ∀ {A B}, P A → B ⊆ A → P B)
    (base : ∀ t, t ≤ 10 → t * (t - 1) ≤ 2 * F t)
    (cut : ∀ a b, 2 ≤ a → 2 ≤ b → a + b - 1 ≤ N → F a + F b ≤ F (a + b - 1))
    (block : ∀ A : VS, 11 ≤ A.card → A.card ≤ N → P A → TwoOn G A →
      (∀ T ⊆ A, T.card < A.card → edges G T ≤ F T.card) → edges G A ≤ F A.card)
    (hp : P S) (hi : S.card ≤ N) : edges G S ≤ F S.card := by
  induction eqn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← eqn]
    by_cases small : S.card ≤ 10
    · have := (complete_bound G S).trans (base _ small)
      omega
    have prev (T : VS) (ts : T ⊆ S) (lt : T.card < S.card) : edges G T ≤ F T.card :=
      ih _ (by omega) (her hp ts) (by omega) rfl
    by_cases hc : TwoOn G S
    · exact block S (by omega) hi hp hc prev
    obtain ⟨A,sa,B,sb,la,lb,ua,ub,eq,e⟩ := separate (by omega) hc
    have h := cut _ _ la lb (by omega)
    rw [eq] at h
    rw [e]
    exact (Nat.add_le_add (prev A sa ua) (prev B sb ub)).trans h

/-- Only the eleven-cycle implication of weak pancyclicity is used. -/
def Brandt11 (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ S : VS, 11 ≤ S.card → S.card ≤ 24 → TwoOn G S → ¬ Bip G S →
    (S.card - 1)^2 / 4 + 1 < edges G S →
    (∃ k, 11 ≤ k ∧ HasC G S k) → HasC G S 11

/-- The bounded-circumference case, specialized to threshold eleven. -/
def Kopylov11 (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ S : VS, 11 ≤ S.card → S.card ≤ 24 → TwoOn G S → ¬ Bip G S →
    (∀ k, 11 ≤ k → ¬ HasC G S k) →
    edges G S ≤ max (2*S.card + 18) (5*S.card - 15)

/-- The existence part needed from the odd-circumference theorem.
The minimum-degree hypothesis belongs to the original graph on S.
There is no claim about the size of its shortest long odd cycle. -/
def Voss11 (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ S : VS, 21 ≤ S.card → S.card ≤ 41 → TwoOn G S → ¬ Bip G S →
    ∀ δ, 8 ≤ δ → 2*δ + 1 ≤ S.card → (δ = 8 → S.card ≤ 24) → (∀ x ∈ S, δ ≤ deg G S x) → LongOdd G S

theorem nonbipartite_of_classical (br : Brandt11 G) (ko : Kopylov11 G)
    (lo : 11 ≤ S.card) (hi : S.card ≤ 24) (hc : TwoOn G S) (nb : ¬ Bip G S)
    (hn : ¬ HasC G S 11) {m : ℕ}
    (b : (S.card - 1)^2 / 4 + 1 ≤ m) (k₂ : 2*S.card + 18 ≤ m)
    (k₅ : 5*S.card - 15 ≤ m) : edges G S ≤ m := by
  by_contra! he
  have short (k : ℕ) (hk : 11 ≤ k) (c : HasC G S k) : False :=
    hn (br _ lo hi hc nb (b.trans_lt he) ⟨k,hk,c⟩)
  exact he.not_ge ((ko _ lo hi hc nb short).trans (max_le k₂ k₅))

end C11Extremal
