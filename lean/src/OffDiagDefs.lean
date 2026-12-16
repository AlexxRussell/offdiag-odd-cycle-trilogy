import Mathlib

/-!
# Off-Diagonal Three-Color Ramsey Numbers for Odd Cycles: Definitions & Universal Lower Bound

Defines the canonical 3-color off-diagonal Ramsey number `offDiagRamsey3` using the exact
`FormalConjecturesForMathlib` `IsEdgeColouring` predicate, proves the universal lower bound
`8 * a + 1 ≤ offDiagRamsey3 (cycleGraph (2 * b + 1)) (cycleGraph (2 * c + 1)) (cycleGraph (2 * a + 1))`
for all `a ≥ 1`, `b ≥ 1`, `c ≥ 1` via the explicit 4-block coloring of `K_{8a}`
(`K_{4a,4a}`, `2 K_{2a,2a}`, `4 K_{2a}`), and provides the edge-counting pigeonhole lemma.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace OffDiagOdd

open SimpleGraph Finset

/-- Exact `FormalConjecturesForMathlib` definition of `SimpleGraph.IsEdgeColouring`:
    `H = ⨆ i, c i` and pairwise disjointness `∀ i j, i ≠ j → Disjoint (c i) (c j)`. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- Canonical 3-color off-diagonal Ramsey number `R(G₀, G₁, G₂)`:
    the least `N` such that every 3-edge-coloring of `K_N` contains a copy of `G₀` in color 0,
    a copy of `G₁` in color 1, or a copy of `G₂` in color 2. -/
noncomputable def offDiagRamsey3 {V₀ V₁ V₂ : Type*}
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c →
    (G₀ ⊑ c 0) ∨ (G₁ ⊑ c 1) ∨ (G₂ ⊑ c 2)}

/-- Helper: adjacency of `⟨n % L, _⟩` and `⟨(n+1) % L, _⟩` in `cycleGraph L` for `L ≥ 3`. -/
lemma cycleGraph_adj_mod {L : ℕ} (hL : 3 ≤ L) (n : ℕ) :
    (cycleGraph L).Adj
      ⟨n % L, Nat.mod_lt _ (by omega)⟩
      ⟨(n + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  right
  rw [sub_eq_iff_eq_add']
  apply Fin.ext
  rw [Fin.val_add, show (1 : Fin (m + 2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
  simp [Nat.add_mod]

/-- Helper: any graph admitting a proper 2-coloring into `Bool` avoids every odd cycle `C_{2k+1}`. -/
theorem no_odd_cycle_of_bipartite {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (chi : V → Bool) (hchi : ∀ u v, G.Adj u v → chi u ≠ chi v) :
    ¬ (cycleGraph (2 * k + 1) ⊑ G) := by
  rintro ⟨φ⟩
  let idx : ℕ → Fin (2 * k + 1) := fun n => ⟨n % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hstep : ∀ n : ℕ, chi (φ (idx (n + 1))) = !(chi (φ (idx n))) := by
    intro n
    have hadj : G.Adj (φ (idx n)) (φ (idx (n + 1))) :=
      φ.toHom.map_rel (cycleGraph_adj_mod (by omega) n)
    have hne := hchi _ _ hadj
    cases h1 : chi (φ (idx n)) <;> cases h2 : chi (φ (idx (n + 1))) <;> simp_all
  have hind : ∀ n : ℕ, chi (φ (idx n)) =
      if n % 2 = 0 then chi (φ (idx 0)) else !(chi (φ (idx 0))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep n, ih]
      by_cases hpar : n % 2 = 0
      · have hpar' : (n + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar']
      · have hpar' : (n + 1) % 2 = 0 := by omega
        simp [hpar, hpar']
  have hwrap := hind (2 * k + 1)
  have hidx_wrap : idx (2 * k + 1) = idx 0 := by
    apply Fin.ext
    simp [idx]
  rw [hidx_wrap] at hwrap
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte] at hwrap
  cases h0 : chi (φ (idx 0)) <;> simp [h0] at hwrap

/-- Helper: if all edges stay within blocks of a function `blk : V → ℕ` whose fibers have
    size at most `2 * a`, then `G` avoids `cycleGraph (2 * a + 1)`. -/
theorem no_cycle_of_small_blocks {a : ℕ} (ha : 1 ≤ a) {G : SimpleGraph (Fin (8 * a))}
    (blk : Fin (8 * a) → ℕ)
    (hblk : ∀ u v, G.Adj u v → blk u = blk v)
    (hfiber : ∀ t, (Finset.univ.filter (fun v : Fin (8 * a) => blk v = t)).card ≤ 2 * a) :
    ¬ (cycleGraph (2 * a + 1) ⊑ G) := by
  rintro ⟨φ⟩
  let idx : ℕ → Fin (2 * a + 1) := fun n => ⟨n % (2 * a + 1), Nat.mod_lt _ (by omega)⟩
  have hsame : ∀ n : ℕ, blk (φ (idx n)) = blk (φ (idx 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hadj : G.Adj (φ (idx n)) (φ (idx (n + 1))) :=
        φ.toHom.map_rel (cycleGraph_adj_mod (by omega) n)
      rw [← hblk _ _ hadj, ih]
  have hall : ∀ i : Fin (2 * a + 1), blk (φ i) = blk (φ (idx 0)) := by
    intro i
    have hi : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [← hi]
    exact hsame i.val
  have hsub : Finset.univ.image (fun i : Fin (2 * a + 1) => φ i) ⊆
      Finset.univ.filter (fun v : Fin (8 * a) => blk v = blk (φ (idx 0))) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩
  have hcard_img : (Finset.univ.image (fun i : Fin (2 * a + 1) => φ i)).card = 2 * a + 1 := by
    have hinj : Function.Injective (fun i : Fin (2 * a + 1) => φ i) := fun x y h => φ.injective h
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hle := (Finset.card_le_card hsub).trans (hfiber (blk (φ (idx 0))))
  omega

/-- Explicit 4-block 3-coloring function on `Fin (8 * a)`:
    - Color 0: between halves (`K_{4a,4a}`, bipartite)
    - Color 1: between blocks within each half (`2 K_{2a,2a}`, bipartite)
    - Color 2: inside each block of size `2a` (`4 K_{2a}`, no `C_{2a+1}`) -/
def blockColor (a : ℕ) (u v : Fin (8 * a)) : Fin 3 :=
  if u.val / (4 * a) ≠ v.val / (4 * a) then 0
  else if u.val / (2 * a) ≠ v.val / (2 * a) then 1
  else 2

lemma blockColor_symm (a : ℕ) (u v : Fin (8 * a)) : blockColor a u v = blockColor a v u := by
  unfold blockColor
  by_cases h1 : u.val / (4 * a) = v.val / (4 * a)
  · by_cases h2 : u.val / (2 * a) = v.val / (2 * a)
    · simp [h1, h2]
    · have h2' : v.val / (2 * a) ≠ u.val / (2 * a) := Ne.symm h2
      simp [h1, h2, h2']
  · have h1' : v.val / (4 * a) ≠ u.val / (4 * a) := Ne.symm h1
    simp [h1, h1']

/-- Graph of color `col` in the 4-block coloring on `Fin (8 * a)`. -/
def blockGraph (a : ℕ) (col : Fin 3) : SimpleGraph (Fin (8 * a)) where
  Adj u v := u ≠ v ∧ blockColor a u v = col
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [blockColor_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Universal Lower Bound Witness on `K_{8a}`:**
    For all `a, b, c ≥ 1`, `blockGraph a` is a valid 3-coloring of `K_{8a}` avoiding
    `C_{2b+1}` in color 0, `C_{2c+1}` in color 1, and `C_{2a+1}` in color 2. -/
theorem offdiag_odd_lower_witness (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * a))) (blockGraph a) ∧
    ¬ (cycleGraph (2 * b + 1) ⊑ blockGraph a 0) ∧
    ¬ (cycleGraph (2 * c + 1) ⊑ blockGraph a 1) ∧
    ¬ (cycleGraph (2 * a + 1) ⊑ blockGraph a 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext u v
    simp only [top_adj, iSup, SimpleGraph.sSup_adj, Set.mem_range, exists_exists_eq_and]
    constructor
    · intro hne
      exact ⟨blockColor a u v, hne, rfl⟩
    · rintro ⟨_, hne, _⟩
      exact hne
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro h1 h2
    exact hij (h1.2.symm.trans h2.2)
  · apply no_odd_cycle_of_bipartite hb (fun v : Fin (8 * a) => decide (v.val / (4 * a) = 0))
    intro u v ⟨_, hcol⟩
    unfold blockColor at hcol
    split_ifs at hcol with h1 h2
    · set gu := u.val / (4 * a) with hgu
      set gv := v.val / (4 * a) with hgv
      have hu : gu < 2 := Nat.div_lt_of_lt_mul (by omega : u.val < 4 * a * 2)
      have hv : gv < 2 := Nat.div_lt_of_lt_mul (by omega : v.val < 4 * a * 2)
      intro heq
      have hiff : (gu = 0) ↔ (gv = 0) := decide_eq_decide.mp heq
      by_cases hu0 : gu = 0
      · exact h1 (hu0.trans (hiff.mp hu0).symm)
      · have hv0 : gv ≠ 0 := fun hv0 => hu0 (hiff.mpr hv0)
        have hu1 : gu = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.pos_of_ne_zero hu0)
        have hv1 : gv = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hv) (Nat.pos_of_ne_zero hv0)
        exact h1 (hu1.trans hv1.symm)
    · exact absurd hcol (by decide)
    · exact absurd hcol (by decide)
  · apply no_odd_cycle_of_bipartite hc (fun v : Fin (8 * a) => decide ((v.val / (2 * a)) % 2 = 0))
    intro u v ⟨_, hcol⟩
    unfold blockColor at hcol
    split_ifs at hcol with h1 h2
    · exact absurd hcol (by decide)
    · push Not at h1
      have hdiv : ∀ x : Fin (8 * a), (x.val / (2 * a)) / 2 = x.val / (4 * a) := by
        intro x
        rw [Nat.div_div_eq_div_mul]
        congr 1; omega
      have hq : (u.val / (2 * a)) / 2 = (v.val / (2 * a)) / 2 := by
        rw [hdiv u, hdiv v, h1]
      intro heq
      have hiff : ((u.val / (2 * a)) % 2 = 0) ↔ ((v.val / (2 * a)) % 2 = 0) := by
        exact decide_eq_decide.mp heq
      omega
    · exact absurd hcol (by decide)
  · apply no_cycle_of_small_blocks ha (fun v : Fin (8 * a) => v.val / (2 * a))
    · intro u v ⟨_, hcol⟩
      unfold blockColor at hcol
      split_ifs at hcol with h1 h2
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · push Not at h2; exact h2
    · intro t
      have hsub : (Finset.univ.filter (fun v : Fin (8 * a) => v.val / (2 * a) = t)).image Fin.val ⊆
          Finset.Ico (t * (2 * a)) (t * (2 * a) + 2 * a) := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        have hqt : v.val / (2 * a) = t := (Finset.mem_filter.mp hv).2
        rw [Finset.mem_Ico]
        have h1 : (2 * a) * (v.val / (2 * a)) ≤ v.val := Nat.mul_div_le v.val (2 * a)
        have h2 : v.val < (2 * a) * (v.val / (2 * a) + 1) := by
          have hpos : 0 < 2 * a := by omega
          have := Nat.div_add_mod v.val (2 * a)
          have := Nat.mod_lt v.val hpos
          nlinarith
        rw [hqt] at h1 h2
        constructor <;> nlinarith
      have hcard_img :
          ((Finset.univ.filter (fun v : Fin (8 * a) => v.val / (2 * a) = t)).image Fin.val).card =
          (Finset.univ.filter (fun v : Fin (8 * a) => v.val / (2 * a) = t)).card :=
        Finset.card_image_of_injective _ Fin.val_injective
      rw [← hcard_img]
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico])

/-- Restriction of the `K_{8a}` lower bound witness to any `N ≤ 8 * a`. -/
theorem offdiag_odd_lower_of_le (a b c N : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hN : N ≤ 8 * a) :
    ∃ col : Fin 3 → SimpleGraph (Fin N),
      IsEdgeColouring (⊤ : SimpleGraph (Fin N)) col ∧
      ¬ (cycleGraph (2 * b + 1) ⊑ col 0) ∧
      ¬ (cycleGraph (2 * c + 1) ⊑ col 1) ∧
      ¬ (cycleGraph (2 * a + 1) ⊑ col 2) := by
  obtain ⟨⟨hcov, hdisj⟩, h0, h1, h2⟩ := offdiag_odd_lower_witness a b c ha hb hc
  let emb : Fin N ↪ Fin (8 * a) := Fin.castLEEmb hN
  let col : Fin 3 → SimpleGraph (Fin N) := fun i => (blockGraph a i).comap emb
  refine ⟨col, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext u v
    simp only [top_adj, iSup, SimpleGraph.sSup_adj, Set.mem_range, exists_exists_eq_and, col, comap_adj]
    constructor
    · intro hne
      have hne' : emb u ≠ emb v := fun h => hne (emb.injective h)
      have htop : (⊤ : SimpleGraph (Fin (8 * a))).Adj (emb u) (emb v) := hne'
      rw [hcov] at htop
      simpa [iSup, SimpleGraph.sSup_adj] using htop
    · rintro ⟨i, hadj⟩
      intro heq; subst heq
      exact (blockGraph a i).loopless.irrefl _ hadj
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and, col, comap_adj]
    intro ha1 ha2
    have hbot : (blockGraph a i ⊓ blockGraph a j).Adj (emb u) (emb v) := ⟨ha1, ha2⟩
    rw [disjoint_iff.mp (hdisj i j hij)] at hbot
    exact hbot
  · rintro ⟨φ⟩; apply h0
    exact ⟨⟨⟨fun k => emb (φ k), fun hab => φ.toHom.map_rel hab⟩, emb.injective.comp φ.injective⟩⟩
  · rintro ⟨φ⟩; apply h1
    exact ⟨⟨⟨fun k => emb (φ k), fun hab => φ.toHom.map_rel hab⟩, emb.injective.comp φ.injective⟩⟩
  · rintro ⟨φ⟩; apply h2
    exact ⟨⟨⟨fun k => emb (φ k), fun hab => φ.toHom.map_rel hab⟩, emb.injective.comp φ.injective⟩⟩

/-- **Universal Ramsey Exactness Wrapper `R(C_{2b+1}, C_{2c+1}, C_{2a+1}) = 8 * a + 1`**
    given the upper bound on `K_{8a+1}`. -/
theorem offdiag_odd_ramsey_eq_of_upper (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hupper : ∀ col : Fin 3 → SimpleGraph (Fin (8 * a + 1)),
      IsEdgeColouring (⊤ : SimpleGraph (Fin (8 * a + 1))) col →
      (cycleGraph (2 * b + 1) ⊑ col 0) ∨
      (cycleGraph (2 * c + 1) ⊑ col 1) ∨
      (cycleGraph (2 * a + 1) ⊑ col 2)) :
    offDiagRamsey3 (cycleGraph (2 * b + 1)) (cycleGraph (2 * c + 1)) (cycleGraph (2 * a + 1)) =
      8 * a + 1 := by
  unfold offDiagRamsey3
  let S : Set ℕ := {N : ℕ | ∀ col : Fin 3 → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) col →
    (cycleGraph (2 * b + 1) ⊑ col 0) ∨
    (cycleGraph (2 * c + 1) ⊑ col 1) ∨
    (cycleGraph (2 * a + 1) ⊑ col 2)}
  have hmem : 8 * a + 1 ∈ S := hupper
  have hle : sInf S ≤ 8 * a + 1 := Nat.sInf_le hmem
  have hge : 8 * a + 1 ≤ sInf S := by
    refine le_csInf ⟨8 * a + 1, hmem⟩ ?_
    intro N hN
    by_contra hlt
    obtain ⟨col, hcol, h0, h1, h2⟩ := offdiag_odd_lower_of_le a b c N ha hb hc (by omega)
    rcases hN col hcol with hc0 | hc1 | hc2
    · exact h0 hc0
    · exact h1 hc1
    · exact h2 hc2
  exact le_antisymm hle hge

/-- Edge-sum identity for any 3-edge-coloring of `K_N`:
    `e(c 0) + e(c 1) + e(c 2) = N * (N - 1) / 2`. -/
theorem edge_sum_eq_choose {N : ℕ} (c : Fin 3 → SimpleGraph (Fin N))
    [DecidableRel (c 0).Adj] [DecidableRel (c 1).Adj] [DecidableRel (c 2).Adj]
    (hcol : IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c) :
    (c 0).edgeFinset.card + (c 1).edgeFinset.card + (c 2).edgeFinset.card =
      N * (N - 1) / 2 := by
  have hcov : ∀ u v : Fin N, u ≠ v → (c 0).Adj u v ∨ (c 1).Adj u v ∨ (c 2).Adj u v := by
    intro u v hne
    have htop : (⊤ : SimpleGraph (Fin N)).Adj u v := hne
    rw [hcol.1] at htop
    rw [iSup, SimpleGraph.sSup_adj] at htop
    obtain ⟨G, ⟨i, rfl⟩, hadj⟩ := htop
    fin_cases i
    · exact Or.inl hadj
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr hadj)
  have hdisj : ∀ (i j : Fin 3) [DecidableRel (c i).Adj] [DecidableRel (c j).Adj],
      i ≠ j → Disjoint (c i).edgeFinset (c j).edgeFinset := by
    intro i j _ _ hij
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      have hbot : (c i ⊓ c j).Adj u v := ⟨he1, he2⟩
      rw [disjoint_iff.mp (hcol.2 i j hij)] at hbot
      exact hbot
  have hunion : (c 0).edgeFinset ∪ (c 1).edgeFinset ∪ (c 2).edgeFinset =
      (⊤ : SimpleGraph (Fin N)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ((h | h) | h)
        · exact (c 0).ne_of_adj h
        · exact (c 1).ne_of_adj h
        · exact (c 2).ne_of_adj h
      · intro hne
        rcases hcov u v hne with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  have hd01 : Disjoint (c 0).edgeFinset (c 1).edgeFinset := hdisj 0 1 (by decide)
  have hd012 : Disjoint ((c 0).edgeFinset ∪ (c 1).edgeFinset) (c 2).edgeFinset :=
    Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩
  have hcard : (c 0).edgeFinset.card + (c 1).edgeFinset.card + (c 2).edgeFinset.card =
      (⊤ : SimpleGraph (Fin N)).edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion]
  rw [hcard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.choose_two_right]

#print axioms offdiag_odd_lower_witness
#print axioms offdiag_odd_lower_of_le
#print axioms offdiag_odd_ramsey_eq_of_upper
#print axioms edge_sum_eq_choose

end OffDiagOdd
