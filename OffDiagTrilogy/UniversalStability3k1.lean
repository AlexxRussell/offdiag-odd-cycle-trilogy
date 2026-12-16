module

public import Mathlib

@[expose] public section

/-!
# Sharp two-color stability for odd cycles

For k ≥ 3 the least order from which every complete two-coloring avoiding
a monochromatic (2k+1)-cycle has a bipartite color is 3k+1. The stronger
partition statement is `C11Stability.universal_stability`. The specializations
`stability11`, `m0_five` and `r_c11_c11_le_21` appear at the end.

## Two elementary reductions

* Choose a shortest cycle of order at least 2k+1 in a color containing one.
  At order at least 2k+3, every distance-two and distance-three chord has
  the opposite color. The tour 0,2,...,2k+2,2k−1,2k−3,...,3,0 is then
  forbidden. At order 2k+2 the two parity classes give the required core.
* To force some long cycle, restrict to 3k+1 vertices. Close one color
  under the degree-sum rule and then close its complement. Strict degree
  classes give two locally completable parts unless all degrees are tied.
  Counting the contacts of the two parts rules out the first case.
  A spanning path and its endpoint chords rule out the regular case.

## Relation to the classical statements

Faudree, Lesniak and Schiermeyer, *On the circumference of a graph and
its complement* (2009), Theorem 1, give maximum circumference at least
⌈2n/3⌉ for a graph and its complement on n ≥ 6 vertices. At n = 3k+1
this is 2k+1. The proof below establishes the required consequence from
first principles, with no connectivity or density assumption.

Brandt, *A sufficient condition for all short cycles* (1997), considers
nonbipartite graphs of order n and size e with (n−1)²+4 < 4e. In that
setting the absence of a cycle of order 2k+1 bounds the circumference
by 2k. Here simultaneous avoidance in the two colors allows a different
argument. `short_of_nonbipartite_pair` proves the needed implication with
no density test. The one-graph theorem is not assumed or used.
-/

/-! ## 1. Cyclic enumerations and selection -/

section
open SimpleGraph
namespace C11Stability

variable {W : Type} {G : SimpleGraph W} {n : ℕ}

/-- An injective enumeration in cyclic order supplies a graph copy. -/
theorem cycle_nat (hn : 2 ≤ n) (f : ℕ → W)
    (hinj : ∀ i j : ℕ, i < n → j < n → f i = f j → i = j)
    (hadj : ∀ i : ℕ, i+1 < n → G.Adj (f i) (f (i+1)))
    (hclose : G.Adj (f (n-1)) (f 0)) : cycleGraph n ⊑ G := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have step (a : Fin (m+2)) : G.Adj (f a.val) (f (a+1 : Fin (m+2)).val) := by
    rw [Fin.val_add, show (1 : Fin (m+2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m+2 by omega)]
    by_cases h : a.val + 1 < m+2
    · rw [Nat.mod_eq_of_lt h]
      exact hadj _ h
    · rw [show a.val+1 = m+2 by omega, Nat.mod_self, show a.val = m+2-1 by omega]
      exact hclose
  refine ⟨⟨⟨fun a => f a.val, ?_⟩, fun a b h => Fin.ext (hinj _ _ a.isLt b.isLt h)⟩⟩
  intro a b h
  rcases cycleGraph_adj.mp h with h|h
  · rw [sub_eq_iff_eq_add'.mp h]
    exact (step b).symm
  · rw [sub_eq_iff_eq_add'.mp h]
    exact step a

theorem cycle_repr (hn : 2 ≤ n) (h : cycleGraph n ⊑ G) :
    ∃ f : ℕ → W, (∀ i j : ℕ, i < n → j < n → f i = f j → i = j) ∧
    (∀ i : ℕ, i+1 < n → G.Adj (f i) (f (i+1))) ∧ G.Adj (f (n-1)) (f 0) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  obtain ⟨c⟩ := h
  let idx := fun i : ℕ => (⟨i % (m+2), Nat.mod_lt _ (by omega)⟩ : Fin (m+2))
  have step (i : ℕ) : G.Adj (c (idx i)) (c (idx (i+1))) := by
    apply c.toHom.map_rel
    apply cycleGraph_adj.mpr
    right
    rw [sub_eq_iff_eq_add']
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin (m+2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m+2 by omega)]
    exact (Nat.mod_add_mod i (m+2) 1).symm
  refine ⟨fun i => c (idx i), ?_, fun i _ => step i, ?_⟩
  · intro i j hi hj e
    simpa only [idx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      congrArg Fin.val (c.injective e)
  · have e : idx (m+2-1+1) = idx 0 := by apply Fin.ext; simp [idx]
    have hs := step (m+2-1)
    rw [e] at hs
    exact hs

theorem pick_vertices {S : Finset W} (hn : n ≤ S.card) (x : W) :
    ∃ f : ℕ → W, (∀ i, i < n → f i ∈ S) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) := by
  let e := S.equivFin.symm
  refine ⟨fun i => if h : i < S.card then (e ⟨i,h⟩).val else x, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [dif_pos (hi.trans_le hn)]
    exact Subtype.prop _
  · intro i j hi hj h
    dsimp only at h
    rw [dif_pos (hi.trans_le hn), dif_pos (hj.trans_le hn)] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))

end C11Stability

end

/-! ## 2. Shortening the first long cycle -/

section
open SimpleGraph

namespace C11Stability

variable {W : Type} {B G : SimpleGraph W} {n k : ℕ}

/-- Either direction of a short arc. Indices are ordinary natural numbers. -/
def Arc (n d i j : ℕ) : Prop :=
  i+d = j ∨ j+d = i ∨ i+d = j+n ∨ j+d = i+n

private theorem bypass (f : ℕ → W)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (he : ∀ i, i+1 < n → B.Adj (f i) (f (i+1)))
    (hc : B.Adj (f (n-1)) (f 0))
    {i j d : ℕ} (bi : i < n) (bj : j < n) (hd : 2 ≤ d) (hd' : d+2 ≤ n)
    (dist : i+d = j ∨ i+d = j+n) (hij : B.Adj (f i) (f j)) :
    cycleGraph (n-d+1) ⊑ B := by
  rcases dist with h|h
  · let g := fun x => if x ≤ i then x else x+d-1
    have bg (x : ℕ) (bx : x < n-d+1) : g x < n := by
      unfold g; split <;> omega
    apply cycle_nat (by omega) (fun x => f (g x))
    · intro x y bx by' e
      have := hi _ _ (bg _ bx) (bg _ by') e
      unfold g at this; split_ifs at this <;> omega
    · intro x hx
      dsimp only [g]
      split_ifs with hx' hy hy
      · exact he x (by omega)
      · rw [show x = i by omega, show i+1+d-1 = j by omega]
        exact hij
      · omega
      · rw [show x+1+d-1 = (x+d-1)+1 by omega]
        exact he _ (by omega)
    · have hl : g (n-d+1-1) = n-1 := by unfold g; split <;> omega
      have hz : g 0 = 0 := by simp [g]
      rw [hl,hz]; exact hc
  · apply cycle_nat (by omega) (fun x => f (j+x))
    · intro x y bx by' e
      exact Nat.add_left_cancel (hi _ _ (by omega) (by omega) e)
    · intro x hx
      exact he (j+x) (by omega)
    · rw [show j+(n-d+1-1) = i by omega]
      exact hij

/-- Minimality of a long cycle forces all chords that would leave it long
to have the other color. -/
theorem forced_arc (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (f : ℕ → W) (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (he : ∀ i, i+1 < n → B.Adj (f i) (f (i+1)))
    (hc : B.Adj (f (n-1)) (f 0))
    {i j d : ℕ} (bi : i < n) (bj : j < n) (hd : 2 ≤ d) (hd' : d+2 ≤ n)
    (h : ¬ (cycleGraph (n-d+1) ⊑ B)) (dist : Arc n d i j) :
    G.Adj (f i) (f j) := by
  unfold Arc at dist
  have ne : f i ≠ f j := fun e => by have := hi _ _ bi bj e; omega
  refine (hcov _ _ ne).resolve_left fun hij => h ?_
  by_cases h' : i+d = j ∨ i+d = j+n
  · exact bypass f hi he hc bi bj hd hd' h' hij
  · exact bypass f hi he hc bj bi hd hd' (by omega) hij.symm

/-- A cyclic order supported on the distance-two and distance-three chords. -/
private theorem chord_order {m : ℕ} (hm : 2 ≤ m) (f : ℕ → W)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hd : ∀ i j, i < n → j < n → Arc n 2 i j ∨ Arc n 3 i j → G.Adj (f i) (f j))
    (g : ℕ → ℕ) (bg : ∀ x, x < m → g x < n)
    (inj : ∀ x y, x < m → y < m → g x = g y → x = y)
    (step : ∀ x, x+1 < m → Arc n 2 (g x) (g (x+1)) ∨ Arc n 3 (g x) (g (x+1)))
    (last : Arc n 2 (g (m-1)) (g 0) ∨ Arc n 3 (g (m-1)) (g 0)) : cycleGraph m ⊑ G := by
  exact cycle_nat hm (fun x => f (g x))
    (fun x y bx by' e => inj x y bx by' (hi _ _ (bg x bx) (bg y by') e))
    (fun x hx => hd _ _ (bg x (by omega)) (bg _ hx) (step x hx))
    (hd _ _ (bg _ (by omega)) (bg _ (by omega)) last)

section Splices

variable {f : ℕ → W} (hn : 9 ≤ n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hd : ∀ i j, i < n → j < n → Arc n 2 i j ∨ Arc n 3 i j → G.Adj (f i) (f j))

include hn hi hd

/-- In even order, delete 02 and 35 from the two parity cycles and
join their ends by 03 and 25. The order starts 2,4,...,0,3,1,n-1,...,5. -/
theorem even_splice (par : n % 2 = 0) : cycleGraph n ⊑ G := by
  let g := fun x : ℕ => if 2*x+2 < n then 2*x+2 else if 2*x+2 = n then 0
    else if 2*x ≤ n+2 then n+3-2*x else 2*n+3-2*x
  apply chord_order (by omega) f hi hd g
  · intro x hx; unfold g; split_ifs <;> omega
  · intro x y hx hy e; unfold g at e; split_ifs at e <;> omega
  · intro x hx; unfold Arc g; split_ifs <;> omega
  · unfold Arc g; split_ifs <;> omega

omit hd in
/-- In odd order, distance two already gives a Hamiltonian cycle. -/
theorem odd_step_two (par : n % 2 = 1)
    (h2 : ∀ i j, i < n → j < n → Arc n 2 i j → G.Adj (f i) (f j)) : cycleGraph n ⊑ G := by
  let g := fun x : ℕ => if 2*x < n then 2*x else 2*x-n
  have bg (x : ℕ) (hx : x < n) : g x < n := by unfold g; split <;> omega
  apply cycle_nat (by omega) (fun x => f (g x))
  · intro x y hx hy e
    have := hi _ _ (bg x hx) (bg y hy) e
    unfold g at this; split_ifs at this <;> omega
  · intro x hx
    apply h2 _ _ (bg x (by omega)) (bg (x+1) hx)
    unfold Arc g; split_ifs <;> omega
  · apply h2 _ _ (bg _ (by omega)) (bg 0 (by omega))
    unfold Arc g; split_ifs <;> omega

/-- Only indices through 2k+2 are needed. Go up the evens, jump across
to 2k-1, descend the odds to 3, and close. This bypasses any hypothesis
on the circumference or density of the second color. -/
theorem chord_shortcut (hk : 3 ≤ k) (hl : 2*k+3 ≤ n) : cycleGraph (2*k+1) ⊑ G := by
  let g := fun x : ℕ => if x ≤ k+1 then 2*x else 4*k+3-2*x
  apply chord_order (by omega) f hi hd g
  · intro x hx; unfold g; split <;> omega
  · intro x y hx hy e; unfold g at e; split_ifs at e <;> omega
  · intro x hx; unfold Arc g; split_ifs <;> omega
  · unfold Arc g; split_ifs <;> omega

end Splices

/-- Step A with the long-cycle hypothesis on just one of the two colors. -/
theorem shorten_long_cycle (hk : 3 ≤ k)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hlong : ∃ m, 2*k+1 ≤ m ∧ cycleGraph m ⊑ B) :
    cycleGraph (2*k+2) ⊑ B := by
  classical
  let m := Nat.find hlong
  obtain ⟨hm,ht⟩ : 2*k+1 ≤ m ∧ cycleGraph m ⊑ B := Nat.find_spec hlong
  have hne : m ≠ 2*k+1 := fun e => hB (e ▸ ht)
  by_cases h : m = 2*k+2
  · exact h ▸ ht
  have hbound : 2*k+3 ≤ m := by omega
  obtain ⟨f,hi,he,hc⟩ := cycle_repr (by omega) ht
  have force (i j d : ℕ) (bi : i < m) (bj : j < m) (hd : 2 ≤ d) (hd' : d ≤ 3)
      (ha : Arc m d i j) : G.Adj (f i) (f j) :=
    forced_arc hcov f hi he hc bi bj hd (by omega)
      (fun h' => Nat.find_min hlong (show m-d+1 < m by omega) ⟨by omega,h'⟩) ha
  exfalso
  apply hG
  apply chord_shortcut (by omega : 9 ≤ m) hi _ hk hbound
  intro i j bi bj h'
  rcases h' with ha | ha
  · exact force i j 2 bi bj (by omega) (by omega) ha
  · exact force i j 3 bi bj (by omega) (by omega) ha

end C11Stability

end

/-! ## 3. The parity cliques -/

section
/-!
The parity classes of a blue cycle of order `2*k+2` are red cliques if both
colours avoid order `2*k+1`. We use indices in `[0,n)` and make both changes
of origin and reversal explicit.
-/

open SimpleGraph

namespace C11Stability
namespace Parity

variable {W : Type} {B G : SimpleGraph W} {k n : ℕ} {f : ℕ → W}

private structure Tour (B : SimpleGraph W) (n : ℕ) (f : ℕ → W) : Prop where
  inj : ∀ a b : ℕ, a < n → b < n → f a = f b → a = b
  edge : ∀ a b : ℕ, a < n → b < n → (a + 1 = b ∨ a + 1 = b + n) → B.Adj (f a) (f b)

private def rot (n a i : ℕ) := if a + i < n then a + i else a + i - n

private theorem Tour.rotate (t : Tour B n f) {a : ℕ} (ha : a < n) :
    Tour B n (fun i => f (rot n a i)) := by
  have bound : ∀ i, i < n → rot n a i < n := by
    intro i hi
    unfold rot
    split <;> omega
  constructor
  · intro i j hi hj he
    have h := t.inj _ _ (bound i hi) (bound j hj) he
    unfold rot at h
    split_ifs at h <;> omega
  · intro i j hi hj hs
    apply t.edge _ _ (bound i hi) (bound j hj)
    unfold rot
    split_ifs <;> omega

private def revIndex (n i : ℕ) := if i = 0 then 0 else n - i

private theorem Tour.reflect (t : Tour B n f) : Tour B n (fun i => f (revIndex n i)) := by
  have bound : ∀ i, i < n → revIndex n i < n := by
    intro i hi
    unfold revIndex
    split <;> omega
  constructor
  · intro i j hi hj he
    have h := t.inj _ _ (bound i hi) (bound j hj) he
    unfold revIndex at h
    split_ifs at h <;> omega
  · intro i j hi hj hs
    apply Adj.symm
    apply t.edge _ _ (bound j hj) (bound i hi)
    unfold revIndex
    split_ifs <;> omega

/-- A distance-two chord shortens a blue cycle by one. -/
private theorem noTwoAtZero (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) : ¬ B.Adj (f 0) (f 2) := by
  intro h
  apply hB
  let p (i : ℕ) := if i = 0 then 0 else i+1
  have hp : ∀ i, i < 2*k+1 → p i < 2*k+2 := by
    intro i hi
    unfold p
    split <;> omega
  apply cycle_nat (by omega) (fun i => f (p i))
  · intro i j hi hj he
    have e := t.inj _ _ (hp i hi) (hp j hj) he
    unfold p at e
    split_ifs at e <;> omega
  · intro i hi
    by_cases hz : i = 0
    · subst i
      exact h
    apply t.edge _ _ (hp i (by omega)) (hp (i+1) hi)
    unfold p
    split_ifs <;> first | contradiction | omega
  · apply t.edge _ _ (hp _ (by omega)) (hp 0 (by omega))
    unfold p
    split_ifs <;> omega

private theorem noTwo (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (a b : ℕ) (ha : a < 2*k+2) (hb : b < 2*k+2)
    (hab : a + 2 = b ∨ a + 2 = b + (2*k+2)) : ¬ B.Adj (f a) (f b) := by
  have h := noTwoAtZero hk (t.rotate ha) hB
  have hz : rot (2*k+2) a 0 = a := by simp [rot, ha]
  have hs : rot (2*k+2) a 2 = b := by unfold rot; split <;> omega
  rw [hz, hs] at h
  exact h

/-- The two blue chords would give the tour `0,j,j-1,…,2,j+1,…,2*k+1`. -/
private theorem forcedChord (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B))
    {j : ℕ} (hlo : 4 ≤ j) (hhi : j+4 ≤ 2*k+2) (h : B.Adj (f 0) (f j)) :
    G.Adj (f 2) (f (j+1)) := by
  apply (hcov _ _ (fun e => by
    have := t.inj 2 (j+1) (by omega) (by omega) e
    omega)).resolve_left
  intro bad
  apply hB
  let p (i : ℕ) := if i = 0 then 0 else if i < j then j+1-i else i+1
  have hp : ∀ i, i < 2*k+1 → p i < 2*k+2 := by
    intro i hi
    unfold p
    split_ifs <;> omega
  apply cycle_nat (by omega) (fun i => f (p i))
  · intro i l hi hl he
    have e := t.inj _ _ (hp i hi) (hp l hl) he
    unfold p at e
    split_ifs at e <;> omega
  · intro i hi
    by_cases hz : i = 0
    · rw [hz, show p 0 = 0 by rfl, show p (0+1) = j by unfold p; split_ifs <;> first | contradiction | omega]
      exact h
    by_cases he : i+1 = j
    · rw [show p i = 2 by unfold p; split_ifs <;> omega,
        show p (i+1) = j+1 by unfold p; split_ifs <;> omega]
      exact bad
    by_cases hl : i+1 < j
    · apply Adj.symm
      apply t.edge _ _ (hp (i+1) hi) (hp i (by omega))
      unfold p
      split_ifs <;> first | contradiction | omega
    · apply t.edge _ _ (hp i (by omega)) (hp (i+1) hi)
      unfold p
      split_ifs <;> first | contradiction | omega
  · apply t.edge _ _ (hp _ (by omega)) (hp 0 (by omega))
    unfold p
    split_ifs <;> omega

/-- The reflected tour omits only vertex `2*k+1`. -/
private theorem reflectedChord (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B))
    {j : ℕ} (hlo : 4 ≤ j) (hhi : j+4 ≤ 2*k+2) (h : B.Adj (f 0) (f j)) :
    G.Adj (f (2*k)) (f (j-1)) := by
  have revj : revIndex (2*k+2) (2*k+2-j) = j := by unfold revIndex; split <;> omega
  have h' : B.Adj (f (revIndex (2*k+2) 0)) (f (revIndex (2*k+2) (2*k+2-j))) := by
    rw [revj]
    exact h
  have R := forcedChord hk t.reflect hcov hB (j := 2*k+2-j) (by omega) (by omega) h'
  rw [show revIndex (2*k+2) 2 = 2*k by unfold revIndex; split <;> omega,
      show revIndex (2*k+2) (2*k+2-j+1) = j-1 by unfold revIndex; split <;> omega] at R
  exact R

/-- Traverse the even path `2*k,2*k-2,…,2` and then the full odd path
`j+1,j+3,…,2*k+1,1,…,j-1`. The only cross-edges are the two forced chords. -/
private theorem redSplice (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (two : ∀ a b : ℕ, a < 2*k+2 → b < 2*k+2 →
      (a+2 = b ∨ a+2 = b+(2*k+2)) → G.Adj (f a) (f b))
    {j : ℕ} (hlo : 4 ≤ j) (hhi : j+4 ≤ 2*k+2) (heven : j % 2 = 0)
    (forward : G.Adj (f 2) (f (j+1))) (back : G.Adj (f (2*k)) (f (j-1))) :
    cycleGraph (2*k+1) ⊑ G := by
  let p (i : ℕ) := if i < k then 2*(k-i) else rot (2*k+2) (j+1) (2*(i-k))
  have hp : ∀ i, i < 2*k+1 → p i < 2*k+2 := by
    intro i hi
    unfold p rot
    split_ifs <;> omega
  apply cycle_nat (by omega) (fun i => f (p i))
  · intro i l hi hl he
    have e := t.inj _ _ (hp i hi) (hp l hl) he
    unfold p rot at e
    split_ifs at e <;> omega
  · intro i hi
    by_cases he : i+1 = k
    · rw [show p i = 2 by unfold p; split <;> omega,
          show p (i+1) = j+1 by unfold p rot; split_ifs <;> omega]
      exact forward
    by_cases hl : i+1 < k
    · apply Adj.symm
      apply two _ _ (hp (i+1) hi) (hp i (by omega))
      unfold p
      split_ifs <;> omega
    · apply two _ _ (hp i (by omega)) (hp (i+1) hi)
      unfold p rot
      split_ifs <;> omega
  ·
    rw [show p (2*k+1-1) = j-1 by unfold p rot; split_ifs <;> omega,
        show p 0 = 2*k by unfold p; split <;> omega]
    exact back.symm

private theorem noEvenChord (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    {j : ℕ} (hj : j < 2*k+2) (heven : j % 2 = 0) : ¬ B.Adj (f 0) (f j) := by
  intro h
  have h0 : 0 ≠ j := fun e => h.ne (congrArg f e)
  have h2 : 2 ≠ j := fun e => noTwo hk t hB 0 j (by omega) hj (by omega) h
  have hlast : j ≠ 2*k := fun e => noTwo hk t hB j 0 hj (by omega) (by omega) h.symm
  have hlo : 4 ≤ j := by omega
  have hhi : j+4 ≤ 2*k+2 := by omega
  have two : ∀ a b : ℕ, a < 2*k+2 → b < 2*k+2 →
      (a+2 = b ∨ a+2 = b+(2*k+2)) → G.Adj (f a) (f b) := by
    intro a b ha hb hab
    have ne : f a ≠ f b := fun e => by
      have := t.inj _ _ ha hb e
      omega
    exact (hcov _ _ ne).resolve_left (noTwo hk t hB a b ha hb hab)
  have forward := forcedChord hk t hcov hB hlo hhi h
  have back := reflectedChord hk t hcov hB hlo hhi h
  apply hG
  by_cases small : k = 3
  · -- At order eight, j = 4, the red tour is 6,4,2,5,7,1,3.
    subst k
    have : j = 4 := by omega
    subst j
    exact redSplice (k := 3) (j := 4) hk t two hlo hhi heven forward back
  exact redSplice hk t two hlo hhi heven forward back

private theorem noSameParity (hk : 3 ≤ k) (t : Tour B (2*k+2) f)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (a b : ℕ) (ha : a < 2*k+2) (hb : b < 2*k+2) (heven : a % 2 = b % 2) :
    ¬ B.Adj (f a) (f b) := by
  let j := if a ≤ b then b-a else b+(2*k+2)-a
  have hj : j < 2*k+2 := by unfold j; split <;> omega
  have jeven : j % 2 = 0 := by unfold j; split <;> omega
  have h := noEvenChord hk (t.rotate ha) hcov hB hG hj jeven
  have hz : rot (2*k+2) a 0 = a := by simp [rot, ha]
  have hs : rot (2*k+2) a j = b := by unfold rot j; split_ifs <;> omega
  rw [hz, hs] at h
  exact h

end Parity

open Parity

/-- The two parity classes on the longer cycle are blue-independent. -/
theorem parity_cliques {W : Type} [DecidableEq W] {k : ℕ} (hk : 3 ≤ k)
    (B G : SimpleGraph W) (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hC : cycleGraph (2*k+2) ⊑ B) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P.card = k+1 ∧ Q.card = k+1 ∧
      (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) := by
  obtain ⟨f, hinj, step, last⟩ := cycle_repr (by omega) hC
  have t : Tour B (2*k+2) f := by
    refine ⟨hinj, ?_⟩
    intro a b ha hb hab
    rcases hab with rfl | hab
    · exact step a hb
    · rw [show a = 2*k+2-1 by omega, show b = 0 by omega]
      exact last
  let side (d : ℕ) := (Finset.range (k+1)).image (fun i => f (2*i+d))
  have card (d : ℕ) (hd : d ≤ 1) : (side d).card = k+1 := by
    unfold side
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi l hl e
    simp only [Finset.mem_coe, Finset.mem_range] at hi hl
    have := hinj (2*i+d) (2*l+d) (by omega) (by omega) e
    omega
  have indep (d : ℕ) (hd : d ≤ 1) : ∀ u ∈ side d, ∀ v ∈ side d, ¬ B.Adj u v := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi hl
    exact noSameParity hk t hcov hB hG _ _ (by omega) (by omega) (by omega)
  refine ⟨side 0, side 1, ?_, card 0 (by omega), card 1 (by omega),
    indep 0 (by omega), indep 1 (by omega)⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨l, hl, e⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hi hl
  have := hinj (2*l+1) (2*i+0) (by omega) (by omega) e
  omega


end C11Stability

end

/-! ## 4. Prescribed paths in cliques and complete bipartite graphs -/

section
/-!
Paths inside the complete bipartite core. We count vertices, including
both prescribed endpoints. The supporting finset lets us prepend vertices
and concatenate paths without introducing repetitions.
-/

open SimpleGraph

namespace C11Stability.CorePath

variable {W : Type} [DecidableEq W] {G : SimpleGraph W}
  {A D : Finset W} {m n : ℕ} {x y u v : W}

def Segment (G : SimpleGraph W) (A : Finset W) (n : ℕ) (x y : W) : Prop :=
  0 < n ∧ ∃ f : ℕ → W,
    f 0 = x ∧ f (n - 1) = y ∧
    (∀ i, i < n → f i ∈ A) ∧
    (∀ i j, i < n → j < n → f i = f j → i = j) ∧
    (∀ i, i+1 < n → G.Adj (f i) (f (i+1)))

omit [DecidableEq W] in
theorem Segment.mono (p : Segment G A n x y) (h : A ⊆ D) : Segment G D n x y := by
  obtain ⟨hn, f, hx, hy, hf, hi, he⟩ := p
  exact ⟨hn, f, hx, hy, fun i hh => h (hf i hh), hi, he⟩

omit [DecidableEq W] in
theorem Segment.close (p : Segment G A n x y) (hn : 2 ≤ n) (e : G.Adj y x) :
    cycleGraph n ⊑ G := by
  obtain ⟨_, f, hx, hy, _, hi, he⟩ := p
  exact cycle_nat hn f hi he (by rw [hx, hy]; exact e)

theorem Segment.prepend (p : Segment G A n x y) (hu : u ∉ A) (e : G.Adj u x) :
    Segment G (insert u A) (n + 1) u y := by
  obtain ⟨hn, f, hx, hy, hf, hi, he⟩ := p
  let g : ℕ → W
    | 0 => u
    | i+1 => f i
  refine ⟨by omega, g, rfl, ?_, ?_, ?_, ?_⟩
  · rw [show n + 1 - 1 = n - 1 + 1 by omega]
    exact hy
  · rintro (_|i) hh
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hf i (by omega))
  · rintro (_|i) (_|j) ti tj eq
    · rfl
    · exact (hu ((show u = f j from eq).symm ▸ hf j (by omega))).elim
    · exact (hu ((show f i = u from eq) ▸ hf i (by omega))).elim
    · exact congrArg Nat.succ (hi i j (by omega) (by omega) eq)
  · rintro (_|i) hh
    · change G.Adj u (f 0)
      rwa [hx]
    · exact he i (by omega)

theorem Segment.append (p : Segment G A m x y) (q : Segment G D n u v)
    (hd : Disjoint A D) (e : G.Adj y u) : Segment G (A ∪ D) (m + n) x v := by
  obtain ⟨hm, f, hx, hy, hf, hfi, hfe⟩ := p
  obtain ⟨hn, g, hu, hv, hg, hgi, hge⟩ := q
  let w := fun i => if i < m then f i else g (i - m)
  have ne : ∀ i j, i < m → j < n → f i ≠ g j := by
    intro i j a b eq
    exact Finset.disjoint_left.mp hd (hf i a) (eq.symm ▸ hg j b)
  refine ⟨by omega, w, by simpa [w, hm] using hx, ?_, ?_, ?_, ?_⟩
  · simp only [w, if_neg (show ¬m+n-1 < m by omega), show m+n-1-m = n-1 by omega, hv]
  · intro i a
    dsimp [w]
    split
    · exact Finset.mem_union_left _ (hf _ (by omega))
    · exact Finset.mem_union_right _ (hg _ (by omega))
  · intro i j a b eq
    dsimp [w] at eq
    split at eq <;> split at eq
    · exact hfi _ _ (by omega) (by omega) eq
    · exact (ne _ _ (by omega) (by omega) eq).elim
    · exact (ne _ _ (by omega) (by omega) eq.symm).elim
    · have := hgi _ _ (by omega) (by omega) eq
      omega
  · intro i a
    dsimp [w]
    split <;> split
    · exact hfe i (by omega)
    · rw [show i = m-1 by omega, show m-1+1-m = 0 by omega, hy, hu]
      exact e
    · omega
    · rw [show i+1-m = i-m+1 by omega]
      exact hge _ (by omega)

omit [DecidableEq W] in
/-- A prescribed number of vertices in a clique can be listed in any order. -/
theorem in_clique (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b)
    (hn : 0 < n) (ha : n ≤ A.card) (w : W) :
    ∃ x ∈ A, ∃ y ∈ A, Segment G A n x y := by
  obtain ⟨f, hf, hi⟩ := pick_vertices ha w
  refine ⟨f 0, hf 0 hn, f (n-1), hf (n-1) (by omega), hn, f, rfl, rfl, hf, hi, ?_⟩
  intro i hh
  exact h _ (hf i (by omega)) _ (hf _ hh) (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i)
    (hi i _ (by omega) hh eq))

/-- Construct an alternating path after prescribing one endpoint on each side.
The induction reserves the first two vertices before finding the tail. -/
theorem alternate (hm : 1 ≤ m) (hd : Disjoint A D)
    (ha : m ≤ A.card) (hb : m ≤ D.card)
    (hc : ∀ a ∈ A, ∀ d ∈ D, G.Adj a d) (hx : x ∈ A) (hy : y ∈ D) :
    Segment G (A ∪ D) (2*m) x y := by
  induction m generalizing A D x y with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      have p : Segment G D 1 y y := by
        exact ⟨by omega, fun _ => y, rfl, rfl, fun _ _ => hy,
          fun _ _ _ _ _ => by omega, fun _ h' => by omega⟩
      apply (p.prepend (Finset.disjoint_left.mp hd hx) (hc x hx y hy)).mono
      exact Finset.insert_subset (Finset.mem_union_left _ hx) Finset.subset_union_right
    have ca := Finset.card_erase_of_mem hx
    have cb := Finset.card_erase_of_mem hy
    obtain ⟨a, ha'⟩ := Finset.card_pos.mp (show 0 < (A.erase x).card by omega)
    obtain ⟨d, hd'⟩ := Finset.card_pos.mp (show 0 < (D.erase y).card by omega)
    have ad := (Finset.mem_erase.mp hd').2
    have cd := Finset.card_erase_of_mem ad
    have ya := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd').1.symm, hy⟩
    have tail := ih (by omega) (hd.mono (Finset.erase_subset x A) (Finset.erase_subset d D))
      (by omega) (by omega)
      (fun a' t d' s => hc _ (Finset.mem_of_mem_erase t) _ (Finset.mem_of_mem_erase s)) ha' ya
    have hn : d ∉ A.erase x ∪ D.erase d := by
      simp [Finset.disjoint_right.mp hd ad]
    have hn' : x ∉ insert d (A.erase x ∪ D.erase d) := by
      have hxd : x ≠ d := fun eq => Finset.disjoint_left.mp hd hx (eq.symm ▸ ad)
      simp [hxd, Finset.disjoint_left.mp hd hx]
    rw [show 2 * (m + 1) = 2*m+1+1 by omega]
    apply ((tail.prepend hn (hc _ (Finset.mem_of_mem_erase ha') _ ad).symm).prepend hn'
      (hc _ hx _ ad)).mono
    exact Finset.insert_subset (Finset.mem_union_left _ hx)
      (Finset.insert_subset (Finset.mem_union_right _ ad)
        (Finset.union_subset_union (Finset.erase_subset _ _) (Finset.erase_subset _ _)))

/-- Prescribing two distinct endpoints on the first side costs one extra
vertex there. -/
theorem alternate_same (hm : 1 ≤ m) (hd : Disjoint A D)
    (ha : m + 1 ≤ A.card) (hb : m ≤ D.card)
    (hc : ∀ a ∈ A, ∀ d ∈ D, G.Adj a d) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    Segment G (A ∪ D) (2*m+1) x y := by
  obtain ⟨d, hd'⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have p := alternate hm (hd.symm.mono_right (Finset.erase_subset x A)) hb
    (by rw [Finset.card_erase_of_mem hx]; omega)
    (fun d' t a s => (hc _ (Finset.mem_of_mem_erase s) d' t).symm)
    hd' (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
  have hn : x ∉ D ∪ A.erase x := by simp [Finset.disjoint_left.mp hd hx]
  apply (p.prepend hn (hc _ hx _ hd')).mono
  exact Finset.insert_subset (Finset.mem_union_left _ hx)
    (Finset.union_subset Finset.subset_union_right
      ((Finset.erase_subset x A).trans Finset.subset_union_left))


end C11Stability.CorePath

namespace C11Stability

open CorePath

theorem CorePath.clique_segment {W : Type} [DecidableEq W] {G : SimpleGraph W}
    {A : Finset W} {n : ℕ} {x y : W} (hn : 2 ≤ n) (ha : n ≤ A.card)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : Segment G A n x y := by
  induction n generalizing A x with
  | zero => omega
  | succ n ih =>
    have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
    have ca := Finset.card_erase_of_mem hx
    have p : ∃ a ∈ A.erase x, Segment G (A.erase x) n a y := by
      by_cases h : n = 1
      · subst n
        exact ⟨y, hy', by omega, fun _ => y, rfl, rfl, fun _ _ => hy',
          fun _ _ _ _ _ => by omega, fun _ h' => by omega⟩
      have cb := Finset.card_erase_of_mem hy'
      obtain ⟨a, h⟩ := Finset.card_pos.mp (show 0 < ((A.erase x).erase y).card by omega)
      obtain ⟨ay, aa⟩ := Finset.mem_erase.mp h
      exact ⟨a, aa, ih (by omega) (by omega)
        (fun _ t _ s => hc _ (Finset.mem_of_mem_erase t) _ (Finset.mem_of_mem_erase s))
        aa hy' ay⟩
    obtain ⟨a, aa, q⟩ := p
    obtain ⟨ax, aa'⟩ := Finset.mem_erase.mp aa
    apply (q.prepend (Finset.notMem_erase _ _) (hc _ hx _ aa' ax.symm)).mono
    exact Finset.insert_subset hx (Finset.erase_subset _ _)

/-- Two disjoint cross edges close prescribed paths in disjoint cliques. -/
theorem two_clique_cycle {W : Type} [DecidableEq W] {k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph W) (A D : Finset W) (hd : Disjoint A D) (ha : k ≤ A.card)
    (hdc : k+1 ≤ D.card)
    (ca : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (cd : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → G.Adj u v)
    {a b c d : W} (haA : a ∈ A) (hbD : b ∈ D) (hcA : c ∈ A) (hdD : d ∈ D)
    (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b) (hcd : G.Adj c d) :
    cycleGraph (2*k+1) ⊑ G := by
  have p := clique_segment (by omega) ha ca haA hcA hac
  have q := clique_segment (by omega) hdc cd hdD hbD hbd.symm
  rw [show 2*k+1 = k+(k+1) by omega]
  exact (p.append q hd hcd).close (by omega) hab.symm


end C11Stability

end

/-! ## 5. Absorbing the exterior vertices -/

section
/-!
# Extending the complete bipartite core

Use a vertex's blue neighbours in the core to determine its side. This
also classifies the core vertices, since each touches all of the opposite
side. Vertices with no blue attachments are handled last.
-/

open SimpleGraph

namespace C11Stability

open CorePath

namespace Exterior

variable {W : Type} {k : ℕ} {B G : SimpleGraph W} {A D : Finset W} {x y z : W}

def Touch (B : SimpleGraph W) (A : Finset W) (x : W) : Prop :=
  ∃ a ∈ A, B.Adj x a

def Free (B : SimpleGraph W) (A D : Finset W) (z : W) : Prop :=
  ¬ Touch B A z ∧ ¬ Touch B D z

theorem Touch.outside (hx : Touch B A x)
    (ha : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v) : x ∉ A := by
  obtain ⟨a, t, e⟩ := hx
  exact fun h => ha _ h _ t e

theorem member_touches (hd : 1 ≤ D.card)
    (hc : ∀ a ∈ A, ∀ d ∈ D, B.Adj a d) (hx : x ∈ A) : Touch B D x := by
  obtain ⟨d, h⟩ := Finset.card_pos.mp hd
  exact ⟨d, h, hc _ hx _ h⟩

variable [DecidableEq W]

/-- The two prescribed attachments are joined by a path of length 2k−1. -/
theorem not_both (hk : 3 ≤ k) (hB : ¬ (cycleGraph (2*k+1) ⊑ B))
    (hd : Disjoint A D) (ha : k ≤ A.card) (hb : k ≤ D.card)
    (ia : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v)
    (id' : ∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v)
    (hc : ∀ a ∈ A, ∀ d ∈ D, B.Adj a d)
    (xa : Touch B A x) (xd : Touch B D x) : False := by
  have out : x ∉ A ∪ D := by simp [xa.outside ia, xd.outside id']
  obtain ⟨a, am, ea⟩ := xa
  obtain ⟨d, dm, ed⟩ := xd
  have p := alternate (by omega) hd ha hb hc am dm
  exact hB ((p.prepend out ea).close (by omega) ed.symm)

/-- Two exterior vertices complete to both cliques in G give a cycle
using k and k−1 vertices from them, independently of their mutual edge. -/
theorem no_pair (hk : 3 ≤ k)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hd : Disjoint A D) (ha : k ≤ A.card) (hb : k-1 ≤ D.card)
    (ia : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v)
    (id' : ∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v)
    (hx : x ∉ A ∪ D) (hy : y ∉ A ∪ D)
    (fx : Free B A D x) (fy : Free B A D y) (hne : x ≠ y) : False := by
  have ca : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v :=
    fun u tu v tv ne => (hcov u v ne).resolve_left (ia _ tu _ tv)
  have cd : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → G.Adj u v :=
    fun u tu v tv ne => (hcov u v ne).resolve_left (id' _ tu _ tv)
  have cover {S : Finset W} {u v : W} (hu : u ∉ S)
      (miss : ¬ Touch B S u) (hv : v ∈ S) : G.Adj u v :=
    (hcov u v (fun eq => hu (eq.symm ▸ hv))).resolve_left (fun e => miss ⟨v, hv, e⟩)
  obtain ⟨a, aa, b, ba, p⟩ := in_clique ca (by omega) ha x
  obtain ⟨c, cd', d, dd, q⟩ := in_clique cd (by omega) hb x
  obtain ⟨xa, xd⟩ := not_or.mp (mt Finset.mem_union.mpr hx)
  obtain ⟨ya, yd⟩ := not_or.mp (mt Finset.mem_union.mpr hy)
  have dis : Disjoint (insert x A) (insert y D) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    exact ⟨by simp [hne, xd], ya, hd⟩
  have r := (p.prepend xa (cover xa fx.1 aa)).append
    (q.prepend yd (cover yd fy.2 cd')) dis (cover ya fy.1 ba).symm
  apply hG
  rw [show 2*k+1 = k+1+(k-1+1) by omega]
  exact r.close (by omega) (cover xd fx.2 dd).symm

/-- Vertices touching D, including A itself, are independent. With a blue
edge between them, distinct attachments give a blue path of length 2k−2.
A collision forces both neighbourhoods to be the same singleton. -/
theorem touching_independent (hk : 3 ≤ k)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hd : Disjoint A D) (ha : k ≤ A.card) (hb : k ≤ D.card)
    (ia : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v)
    (id' : ∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v)
    (hc : ∀ a ∈ A, ∀ d ∈ D, B.Adj a d)
    (tx : Touch B D x) (ty : Touch B D y) (e : B.Adj x y) : False := by
  have mx : ¬ Touch B A x := fun h => not_both hk hB hd ha hb ia id' hc h tx
  have my : ¬ Touch B A y := fun h => not_both hk hB hd ha hb ia id' hc h ty
  have xa : x ∉ A := fun h => my ⟨x, h, e.symm⟩
  have ya : y ∉ A := fun h => mx ⟨y, h, e⟩
  have xd := tx.outside id'
  have yd := ty.outside id'
  have same (d : W) (td : d ∈ D) (ex : B.Adj x d)
      (c : W) (tc : c ∈ D) (ey : B.Adj y c) : d = c := by
    by_contra ne
    have p := alternate_same (m := k-1) (by omega) hd.symm (by omega) (by omega)
      (fun _ t _ s => (hc _ s _ t).symm) td tc ne
    have ox : x ∉ D ∪ A := by simp [xa, xd]
    have oy : y ∉ insert x (D ∪ A) := by simp [ya, yd, e.ne.symm]
    apply hB
    rw [show 2*k+1 = 2*(k-1)+1+1+1 by omega]
    exact ((p.prepend ox ex).prepend oy e.symm).close (by omega) ey.symm
  obtain ⟨d, td, ex⟩ := tx
  obtain ⟨c, tc, ey⟩ := ty
  have eq := same d td ex c tc ey
  subst c
  have mx' : ¬ Touch B (D.erase d) x := by
    rintro ⟨u, tu, eu⟩
    exact (Finset.mem_erase.mp tu).1 (same u (Finset.mem_of_mem_erase tu) eu d td ey)
  have my' : ¬ Touch B (D.erase d) y := by
    rintro ⟨u, tu, eu⟩
    exact (Finset.mem_erase.mp tu).1 (same d td ex u (Finset.mem_of_mem_erase tu) eu).symm
  exact no_pair hk hcov hG (hd.mono_right (Finset.erase_subset d D)) ha
    (by rw [Finset.card_erase_of_mem td]; omega) ia
    (fun _ t _ s => id' _ (Finset.mem_of_mem_erase t) _ (Finset.mem_of_mem_erase s))
    (by simp [xa, xd]) (by simp [ya, yd]) ⟨mx, mx'⟩ ⟨my, my'⟩ e.ne


theorem Free.outside (ha : 1 ≤ A.card) (hb : 1 ≤ D.card)
    (hc : ∀ a ∈ A, ∀ d ∈ D, B.Adj a d) (fz : Free B A D z) : z ∉ A ∪ D := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact fz.2 (member_touches hb hc h)
  · exact fz.1 (member_touches ha (fun _ s _ t => (hc _ t _ s).symm) h)

/-- A free vertex cannot have a neighbour in each attachment class.
These neighbours would close a path of length 2k−3 through it. -/
theorem no_split (hk : 3 ≤ k) (hB : ¬ (cycleGraph (2*k+1) ⊑ B))
    (hd : Disjoint A D) (ha : k ≤ A.card) (hb : k ≤ D.card)
    (ia : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v)
    (id' : ∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v)
    (hc : ∀ a ∈ A, ∀ d ∈ D, B.Adj a d) (fz : Free B A D z)
    (tx : Touch B A x) (ty : Touch B D y) (ex : B.Adj z x) (ey : B.Adj z y) : False := by
  have ne : x ≠ y := fun eq => not_both hk hB hd ha hb ia id' hc tx (eq.symm ▸ ty)
  have xa := tx.outside ia
  have xd : x ∉ D := fun h => fz.2 ⟨x, h, ex⟩
  have ya : y ∉ A := fun h => fz.1 ⟨y, h, ey⟩
  have yd := ty.outside id'
  have ox : x ∉ A ∪ D := by simp [xa, xd]
  have oz : z ∉ insert x (A ∪ D) := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨ex.ne, fz.outside (by omega) (by omega) hc⟩
  have oy : y ∉ insert z (insert x (A ∪ D)) := by simp [ya, yd, ne.symm, ey.ne.symm]
  obtain ⟨a, am, ea⟩ := tx
  obtain ⟨d, dm, ed⟩ := ty
  have p := alternate (m := k-1) (by omega) hd (by omega) (by omega) hc am dm
  apply hB
  rw [show 2*k+1 = 2*(k-1)+1+1+1 by omega]
  exact (((p.prepend ox ea).prepend oz ex).prepend oy ey.symm).close (by omega) ed.symm

/-- The unassigned vertices may join either side they do not touch.
When both choices work, assign the vertex to the first side. -/
theorem assign_free [Fintype W] (T U F : W → Prop)
    (hf : ∀ z, F z ↔ ¬ T z ∧ ¬ U z)
    (it : ∀ x y, T x → T y → B.Adj x y → False)
    (iu : ∀ x y, U x → U y → B.Adj x y → False)
    (uniq : ∀ x y, F x → F y → x = y)
    (ns : ∀ z x y, F z → T x → U y → B.Adj z x → B.Adj z y → False) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) := by
  classical
  let mayJoin := fun (S : W → Prop) (z : W) => S z ∨ F z ∧ ∀ u, S u → ¬ B.Adj z u
  have other (z : W) (h : ¬ mayJoin T z) : mayJoin U z := by
    by_cases u : U z
    · exact Or.inl u
    have f := (hf z).mpr ⟨fun t => h (Or.inl t), u⟩
    exact Or.inr ⟨f, fun y ty ey => h (Or.inr ⟨f, fun x tx ex => ns z x y f tx ty ex ey⟩)⟩
  have independent (S : W → Prop) (i : ∀ x y, S x → S y → B.Adj x y → False)
      (x y : W) (hx : mayJoin S x) (hy : mayJoin S y) (e : B.Adj x y) : False := by
    rcases hx with sx|⟨fx, mx⟩ <;> rcases hy with sy|⟨fy, my⟩
    · exact i _ _ sx sy e
    · exact my _ sx e.symm
    · exact mx _ sy e
    · exact e.ne (uniq x y fx fy)
  let P := Finset.univ.filter (mayJoin T)
  let Q := Finset.univ.filter (fun z => ¬ mayJoin T z)
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  · ext z
    simp [P, Q, Classical.em]
  · intro x hx y hy
    exact independent T it x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · intro x hx y hy
    exact independent U iu x y (other x (Finset.mem_filter.mp hx).2)
      (other y (Finset.mem_filter.mp hy).2)


end Exterior

open Exterior

/-- The complete blue core can be extended across every other vertex.
This includes any vertex previously deleted as a star centre. -/
theorem extend_core {W : Type} [Fintype W] [DecidableEq W] {k : ℕ}
    (hk : 3 ≤ k) (B G : SimpleGraph W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (A D : Finset W) (hd : Disjoint A D) (ha : A.card = k) (hdc : D.card = k+1)
    (haB : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v)
    (hdB : ∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v)
    (hc : ∀ a ∈ A, ∀ d ∈ D, B.Adj a d) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
      (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) := by
  have hb : k ≤ D.card := by omega
  refine assign_free (Touch B A) (Touch B D) (Free B A D) (fun _ => Iff.rfl) ?_ ?_ ?_ ?_
  · exact fun _ _ => touching_independent hk hcov hB hG hd.symm hb ha.ge hdB haB
      (fun _ t _ s => (hc _ s _ t).symm)
  · exact fun _ _ => touching_independent hk hcov hB hG hd ha.ge hb haB hdB hc
  · intro x y fx fy
    by_contra ne
    exact no_pair hk hcov hG hd ha.ge (by omega) haB hdB
      (fx.outside (by omega) (by omega) hc) (fy.outside (by omega) (by omega) hc) fx fy ne
  · exact fun _ _ _ => no_split hk hB hd ha.ge hb haB hdB hc


end C11Stability

end

/-! ## 6. The complementary star and the bipartition -/

section
/-!
The structural part of two-color stability. Once one color contains a
long cycle, it is that color which has a bipartition. The other color
induces a clique on each side, and all its cross edges meet a single
vertex. The same last argument applies to any initial bipartition.
-/

open SimpleGraph Finset
namespace C11Stability

variable {W : Type} {k : ℕ} {B G : SimpleGraph W} {P Q : Finset W}

/-- A bipartition of B, together with the clique and star conditions on G. -/
def Side [Fintype W] [DecidableEq W] (B G : SimpleGraph W) (P Q : Finset W) : Prop :=
  (∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) ∧
  (∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) ∧
  (∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) ∧
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) ∧
  (∃ s : W, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s)

private theorem complement_clique
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hP : ∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v) :
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v :=
  fun u hu v hv ne => (hcov u v ne).resolve_left (hP u hu v hv)

theorem clique_bound (hk : 3 ≤ k) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hp : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) : P.card ≤ 2*k := by
  by_contra! h
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨f,hf,hi⟩ := pick_vertices (show 2*k+1 ≤ P.card by omega) x
  apply hG
  apply cycle_nat (by omega) f hi
  · intro i he
    exact hp _ (hf _ (by omega)) _ (hf _ he) fun e => by
      have := hi _ _ (by omega) he e
      omega
  · exact hp _ (hf _ (by omega)) _ (hf _ (by omega)) fun e => by
      have := hi _ _ (by omega) (by omega) e
      omega

variable [DecidableEq W]

/-- Two independent cross edges would give the forbidden cycle. Fixing
one edge leaves only the choice of which of its endpoints is the center. -/
theorem cross_star (hk : 3 ≤ k) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hd : Disjoint P Q) (hp : k ≤ P.card) (hq : k+1 ≤ Q.card)
    (cp : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v)
    (cq : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) :
    ∃ s : W, s ∈ P ∪ Q ∧ ∀ a ∈ P, ∀ b ∈ Q, G.Adj a b → a = s ∨ b = s := by
  have meet {a b c d} (ha : a ∈ P) (hb : b ∈ Q) (hc : c ∈ P) (he : d ∈ Q)
      (e : G.Adj a b) (f : G.Adj c d) : c = a ∨ d = b := by
    by_contra! bad
    exact hG (two_clique_cycle hk G P Q hd hp hq cp cq ha hb hc he
      bad.1.symm bad.2.symm e f)
  by_cases edge : ∃ a ∈ P, ∃ b ∈ Q, G.Adj a b
  · obtain ⟨a,ha,b,hb,e⟩ := edge
    by_cases other : ∃ c ∈ P, c ≠ a ∧ G.Adj c b
    · obtain ⟨c,hc,nc,f⟩ := other
      refine ⟨b,mem_union_right _ hb,?_⟩
      intro x hx y hy g
      right
      by_contra yn
      exact nc (((meet hc hb hx hy f g).resolve_right yn).symm.trans
        ((meet ha hb hx hy e g).resolve_right yn))
    · refine ⟨a,mem_union_left _ ha,?_⟩
      intro x hx y hy g
      left
      by_contra xn
      have yb := (meet ha hb hx hy e g).resolve_left xn
      exact other ⟨x,hx,xn,yb ▸ g⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
    exact ⟨a,mem_union_left _ ha,fun x hx y hy e => (edge ⟨x,hx,y,hy,e⟩).elim⟩

/-- Step C. The removed center is outside the resulting complete
bipartite graph, and will be handled like any other exterior vertex. -/
theorem extract_core (hk : 3 ≤ k)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hC : cycleGraph (2*k+2) ⊑ B) :
    ∃ A D : Finset W, Disjoint A D ∧ A.card = k ∧ D.card = k+1 ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v) ∧
      (∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v) ∧
      (∀ a ∈ A, ∀ d ∈ D, B.Adj a d) := by
  obtain ⟨E,O,hd,he,ho,ie,io⟩ := parity_cliques hk B G hcov hB hG hC
  obtain ⟨s,hs,star⟩ := cross_star hk hG hd (by omega) ho.ge
    (complement_clique hcov ie) (complement_clique hcov io)
  have cross (a) (ha : a ∈ E) (b) (hb : b ∈ O) (na : a ≠ s) (nb : b ≠ s) : B.Adj a b :=
    (hcov a b (fun e => disjoint_left.mp hd ha (e.symm ▸ hb))).resolve_right
      (fun g => (star a ha b hb g).elim na nb)
  rcases mem_union.mp hs with h|h
  · refine ⟨E.erase s,O,hd.mono_left (erase_subset _ _),?_,ho,
      fun _ hx _ hy => ie _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy),io,?_⟩
    · rw [card_erase_of_mem h,he,Nat.add_sub_cancel]
    · intro a ha b hb
      exact cross _ (mem_of_mem_erase ha) _ hb (mem_erase.mp ha).1
        (fun e => disjoint_left.mp hd h (e ▸ hb))
  · refine ⟨O.erase s,E,hd.symm.mono_left (erase_subset _ _),?_,he,
      fun _ hx _ hy => io _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy),ie,?_⟩
    · rw [card_erase_of_mem h,ho,Nat.add_sub_cancel]
    · intro b hb a ha
      exact (cross _ ha _ (mem_of_mem_erase hb)
        (fun e => disjoint_left.mp hd (e ▸ ha) h) (mem_erase.mp hb).1).symm

variable [Fintype W]

theorem colorable_of_parts (hu : P ∪ Q = univ)
    (ip : ∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v)
    (iq : ∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) : B.Colorable 2 := by
  have other (x : W) (h : x ∉ P) : x ∈ Q :=
    (mem_union.mp (show x ∈ P ∪ Q by rw [hu]; exact mem_univ _)).resolve_left h
  refine ⟨Coloring.mk (fun x => if x ∈ P then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  split_ifs with hx hy hy
  · exact (ip x hx y hy hxy).elim
  · exact zero_ne_one
  · exact one_ne_zero
  · exact (iq x (other x hx) y (other y hy) hxy).elim

/-- A single long cycle in the first color forces that color to be bipartite,
without any hypothesis on the order of the ambient graph. -/
theorem bipartite_of_long (hk : 3 ≤ k)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hlong : ∃ m, 2*k+1 ≤ m ∧ cycleGraph m ⊑ B) : B.Colorable 2 := by
  obtain ⟨A,D,hd,ha,hc,ia,id',edges⟩ :=
    extract_core hk hcov hB hG (shorten_long_cycle hk hcov hB hG hlong)
  obtain ⟨_,_,_,hu,ip,iq⟩ := extend_core hk B G hcov hB hG A D hd ha hc ia id' edges
  exact colorable_of_parts hu ip iq

/-- Finish from an arbitrary bipartition, assigning every isolated vertex
by its given color and orienting the partition by cardinality. -/
theorem partition_of_bipartite (hk : 3 ≤ k) (hn : 3*k+1 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hG : ¬ (cycleGraph (2*k+1) ⊑ G)) (hb : B.Colorable 2) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = univ ∧ Q.card ≤ P.card ∧
      P.card ≤ 2*k ∧ Side B G P Q := by
  have ordered {P Q : Finset W} (hd : Disjoint P Q) (hu : P ∪ Q = univ)
      (le : Q.card ≤ P.card)
      (ip : ∀ u ∈ P, ∀ v ∈ P, ¬ B.Adj u v)
      (iq : ∀ u ∈ Q, ∀ v ∈ Q, ¬ B.Adj u v) :
      P.card ≤ 2*k ∧ Side B G P Q := by
    have cp := complement_clique hcov ip
    have cq := complement_clique hcov iq
    have bound := clique_bound hk hG cp
    have sum : P.card + Q.card = Fintype.card W := by
      rw [← card_union_of_disjoint hd,hu,card_univ]
    exact ⟨bound,ip,iq,cp,cq,cross_star hk hG hd (by omega) (by omega) cp cq⟩
  obtain ⟨c⟩ := hb
  let A := univ.filter (fun x => c x = 0)
  let D := univ.filter (fun x => c x ≠ 0)
  have hd : Disjoint A D :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have hu : A ∪ D = univ := filter_union_filter_not_eq _ _
  have ia : ∀ u ∈ A, ∀ v ∈ A, ¬ B.Adj u v := by
    intro u hu' v hv e
    exact c.valid e ((mem_filter.mp hu').2.trans (mem_filter.mp hv).2.symm)
  have id' : ∀ u ∈ D, ∀ v ∈ D, ¬ B.Adj u v := by
    intro u hu' v hv e
    have du : c u ≠ 0 := (mem_filter.mp hu').2
    have dv : c v ≠ 0 := (mem_filter.mp hv).2
    exact c.valid e (by omega)
  rcases le_total D.card A.card with le|le
  · exact ⟨A,D,hd,hu,le,ordered hd hu le ia id'⟩
  · have he := (union_comm D A).trans hu
    exact ⟨D,A,hd.symm,he,le,ordered hd.symm he le id' ia⟩

end C11Stability

end

/-! ## 7. Local degree-sum closure -/

section
open SimpleGraph Finset
namespace C11Stability
namespace FLS

variable {W : Type} {G : SimpleGraph W} {n r : ℕ} {S : Finset W}

/-- Paths recorded by their vertex sequences, with order counted in vertices. -/
structure Seq (G : SimpleGraph W) (S : Finset W) (n : ℕ) (f : ℕ → W) : Prop where
  mem : ∀ i, i < n → f i ∈ S
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  adj : ∀ i, i+1 < n → G.Adj (f i) (f (i+1))

def Short (G : SimpleGraph W) (S : Finset W) (r : ℕ) : Prop :=
  ∀ n, r ≤ n → ∀ f, Seq G S n f → ¬ G.Adj (f (n-1)) (f 0)

theorem short_of_noCycle (hr : 3 ≤ r)
    (hG : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ G)) (S : Finset W) :
    Short G S r :=
  fun n hn f h hc => hG n hn (cycle_nat (by omega) f h.inj h.adj hc)

theorem Short.noCycle [Fintype W] (hr : 3 ≤ r) (h : Short G univ r)
    (l : ℕ) (hl : r ≤ l) : ¬ (cycleGraph l ⊑ G) := by
  intro hc
  obtain ⟨f,hi,ha,hc⟩ := cycle_repr (by omega) hc
  exact h l hl f ⟨fun _ _ => mem_univ _,hi,ha⟩ hc

/-- A pair of endpoint chords closes the path with the second segment reversed. -/
theorem Short.no_turn (hs : Short G S r) (hr : 3 ≤ r) {f : ℕ → W}
    (h : Seq G S n f) (i j : ℕ) (hij : i ≤ j) (hj : j+1 < n) (hn : r + j ≤ n + i)
    (ha : G.Adj (f 0) (f (j+1))) (hb : G.Adj (f (n-1)) (f i)) : False := by
  let m := n+i-j
  let p := fun a : ℕ => if a ≤ i then a else n+i-a
  have hm : r ≤ m := by unfold m; omega
  have hp (a) (h' : a < m) : p a < n := by unfold p; unfold m at h'; split <;> omega
  have h0 : p 0 = 0 := if_pos (by omega)
  have hl : p (m-1) = j+1 := by unfold p m; split <;> omega
  apply hs m hm (fun a => f (p a))
  · constructor
    · exact fun a ha' => h.mem _ (hp a ha')
    · intro a b ha' hb' he
      have hh := h.inj _ _ (hp a ha') (hp b hb') he
      unfold p at hh
      unfold m at ha' hb'
      split at hh <;> split at hh <;> omega
    · intro a ha'
      have hn' := hp a (by omega)
      unfold m at ha'
      rcases lt_trichotomy a i with h'|h'|h'
      · rw [show p a = a from if_pos (by omega), show p (a+1) = a+1 from if_pos (by omega)]
        exact h.adj a (by omega)
      · subst a
        rw [show p i = i from if_pos le_rfl, show p (i+1) = n-1 by unfold p; split <;> omega]
        exact hb.symm
      · rw [show p a = p (a+1)+1 by unfold p; split <;> split <;> omega] at hn' ⊢
        exact (h.adj _ hn').symm
  · simpa only [hl, h0] using (show G.Adj (f (p (m-1))) (f (p 0)) by rw [hl,h0]; exact ha.symm)

variable [DecidableEq W]

/-- The two sets of path gaps to which the two endpoints are adjacent. -/
theorem seq_gap_counts [DecidableRel G.Adj] {f : ℕ → W} (hn : 2 ≤ n) (h : Seq G S n f) :
    let T := (range n).image f
    T ⊆ S ∧ T.card = n ∧
    (T.filter (G.Adj (f 0))).card =
      ((range (n-1)).filter fun i => G.Adj (f 0) (f (i+1))).card ∧
    (T.filter (G.Adj (f (n-1)))).card =
      ((range (n-1)).filter fun i => G.Adj (f (n-1)) (f i)).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun i hi => h.mem _ (mem_range.mp hi)
  · rw [card_image_of_injOn, card_range]
    exact fun i hi j hj => h.inj i j (mem_range.mp hi) (mem_range.mp hj)
  · symm
    apply card_bij (fun i _ => f (i+1))
    · intro i hi
      obtain ⟨hu,ha⟩ := mem_filter.mp hi
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩,ha⟩
    · intro i hi j hj he
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact Nat.succ.inj (h.inj _ _ (by omega) (by omega) he)
    · intro v hv
      obtain ⟨hu,ha⟩ := mem_filter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      cases i with
      | zero => exact False.elim (ha.ne rfl)
      | succ i =>
        have := mem_range.mp hi
        exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,rfl⟩
  · symm
    apply card_bij (fun i _ => f i)
    · intro i hi
      obtain ⟨hu,ha⟩ := mem_filter.mp hi
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,ha⟩
    · intro i hi j hj he
      have := mem_range.mp (mem_filter.mp hi).1
      have := mem_range.mp (mem_filter.mp hj).1
      exact h.inj _ _ (by omega) (by omega) he
    · intro v hv
      obtain ⟨hu,ha⟩ := mem_filter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      have := mem_range.mp hi
      have hne : i ≠ n-1 := fun e => ha.ne (congrArg f e.symm)
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,rfl⟩

omit [DecidableEq W] in
theorem Short.gap_disjoint [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    {f : ℕ → W} (h : Seq G S n f) (hn : r ≤ n) :
    Disjoint ((range (n-1)).filter fun i => G.Adj (f 0) (f (i+1)))
      ((range (n-1)).filter fun i => G.Adj (f (n-1)) (f i)) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  have := mem_range.mp (mem_filter.mp hi).1
  exact hs.no_turn hr h i i le_rfl (by omega) (by omega) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem Short.bound [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    {f : ℕ → W} (h : Seq G S n f) (hn : r ≤ n) :
    (S.filter (G.Adj (f 0))).card + (S.filter (G.Adj (f (n-1)))).card < S.card := by
  let T := (range n).image f
  obtain ⟨hst,ht,ht₁,ht₂⟩ := seq_gap_counts (by omega) h
  have him : (T.filter (G.Adj (f 0))).card + (T.filter (G.Adj (f (n-1)))).card ≤ n-1 := by
    rw [ht₁,ht₂,← card_union_of_disjoint (hs.gap_disjoint hr h hn)]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
      (le_of_eq (card_range _))
  have hdis : Disjoint ((S \ T).filter (G.Adj (f 0))) ((S \ T).filter (G.Adj (f (n-1)))) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨hu,ha⟩ := mem_filter.mp hz
    obtain ⟨hzs,hzt⟩ := mem_sdiff.mp hu
    have hne (i) (hi : i < n) : f i ≠ z := fun he => hzt (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
    let g := fun i : ℕ => if i < n then f i else z
    apply hs (n+1) (by omega) g
    · constructor
      · intro i hi
        unfold g
        split
        · exact h.mem _ ‹_›
        · exact hzs
      · intro i j hi hj he
        unfold g at he
        split at he <;> split at he
        · exact h.inj _ _ (by omega) (by omega) he
        · exact False.elim (hne _ (by omega) he)
        · exact False.elim (hne _ (by omega) he.symm)
        · omega
      · intro i hi
        unfold g
        rw [if_pos (show i < n by omega)]
        split
        · exact h.adj _ ‹_›
        · rw [show i = n-1 by omega]
          exact (mem_filter.mp hz').2
    · simpa [g, show 0 < n by omega] using ha.symm
  have hout := card_le_card (union_subset
    (filter_subset (G.Adj (f 0)) (S \ T)) (filter_subset (G.Adj (f (n-1))) (S \ T)))
  rw [card_union_of_disjoint hdis] at hout
  have hsplit (x : W) : (S.filter (G.Adj x)).card =
      (T.filter (G.Adj x)).card + ((S \ T).filter (G.Adj x)).card := by
    have he : T ∪ S \ T = S := by exact union_sdiff_of_subset hst
    conv_lhs => rw [← he, filter_union]
    apply card_union_of_disjoint
    exact disjoint_sdiff_self_right.mono (filter_subset _ _) (filter_subset _ _)
  rw [hsplit, hsplit (f (n-1))]
  have hcount := card_sdiff_add_card_eq_card hst
  change (S \ T).card + T.card = S.card at hcount
  change T.card = n at ht
  omega

/-- Adding an edge of degree sum at least the order does not create a first
cycle of order at least `r`. The degree test and all cycles are local to `S`. -/
theorem Short.add_edge [DecidableRel G.Adj] (hs : Short G S r) (hr : 3 ≤ r)
    (x y : W) (hxy : S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card) :
    Short (G ⊔ edge x y) S r := by
  intro n hn f h hc
  let nxt := fun a : ℕ => if a+1 < n then a+1 else 0
  have step (a : ℕ) (ha : a < n) : (G ⊔ edge x y).Adj (f a) (f (nxt a)) := by
    unfold nxt
    split
    · exact h.adj a ‹_›
    · rw [show a = n-1 by omega]; exact hc
  obtain ⟨a,ha,hbad⟩ : ∃ a < n, ¬ G.Adj (f a) (f (nxt a)) := by
    by_contra! hall
    apply hs n hn f ⟨h.mem,h.inj,?_⟩
    · simpa [nxt,show n-1+1 = n by omega] using hall (n-1) (by omega)
    · intro i hi
      simpa [nxt,hi] using hall i (by omega)
  let p := fun i : ℕ => if a+1+i < n then a+1+i else a+1+i-n
  have hp (i) (hi : i < n) : p i < n := by unfold p; split <;> omega
  have hp₀ : p 0 = nxt a := by unfold p nxt; split <;> omega
  have hp₁ : p (n-1) = a := by unfold p; split <;> omega
  have hinj (i j) (hi : i < n) (hj : j < n) (he : f (p i) = f (p j)) : i = j := by
    have hh := h.inj _ _ (hp i hi) (hp j hj) he
    unfold p at hh
    split at hh <;> split at hh <;> omega
  have hlast : f (p (n-1)) = x ∧ f (p 0) = y ∨ f (p (n-1)) = y ∧ f (p 0) = x := by
    rw [hp₁,hp₀]
    exact ((edge_adj ..).mp ((step a ha).resolve_left hbad)).1
  have hpath : Seq G S n (fun i => f (p i)) := by
    refine ⟨fun i hi => h.mem _ (hp i hi),hinj,?_⟩
    intro i hi
    have hp' : nxt (p i) = p (i+1) := by
      unfold nxt p
      split <;> split <;> split <;> omega
    have hadj := step (p i) (hp i (by omega))
    rw [hp'] at hadj
    rcases hadj with hadj|hadj
    · exact hadj
    exfalso
    have he := ((edge_adj ..).mp hadj).1
    have hneq : f (p i) ≠ f (p (n-1)) := fun e => by
      have := hinj i (n-1) (by omega) (by omega) e
      omega
    have hforb : f (p i) ≠ f (p 0) ∨ f (p (i+1)) ≠ f (p (n-1)) := by
      by_contra! he'
      have := hinj i 0 (by omega) (by omega) he'.1
      have := hinj (i+1) (n-1) (by omega) (by omega) he'.2
      omega
    rcases hlast with hlast|hlast <;> rcases he with he|he <;> rcases hforb with hh|hh <;>
      first | exact hneq (he.1.trans hlast.1.symm) | exact hh (he.1.trans hlast.2.symm)
            | exact hh (he.2.trans hlast.1.symm)
  have hlt := hs.bound hr hpath hn
  rcases hlast with ⟨e,e'⟩|⟨e,e'⟩ <;> rw [e,e'] at hlt <;> omega

theorem closure [Fintype W] (B : SimpleGraph W) (r : ℕ) (hr : 3 ≤ r)
    (hB : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ B)) (S : Finset W) :
    ∃ H : SimpleGraph W, B ≤ H ∧ Short H S r ∧
    (∀ [DecidableRel H.Adj] (x y : W), x ≠ y →
      S.card ≤ (S.filter (H.Adj x)).card + (S.filter (H.Adj y)).card → H.Adj x y) := by
  classical
  let A : Set (SimpleGraph W) := {H | B ≤ H ∧ Short H S r}
  obtain ⟨H,hH,hmax⟩ := A.toFinite.exists_maximal ⟨B,le_rfl,short_of_noCycle hr hB S⟩
  change B ≤ H ∧ Short H S r at hH
  refine ⟨H,hH.1,hH.2,?_⟩
  intro _ x y hne hdeg
  have he : H ⊔ edge x y ≤ H :=
    hmax ⟨hH.1.trans le_sup_left,hH.2.add_edge hr x y hdeg⟩ le_sup_left
  exact he (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩))

end FLS

open FLS

theorem fls_closure {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) (r : ℕ)
    (hr : 3 ≤ r) (hB : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ B)) :
    ∃ H : SimpleGraph W, B ≤ H ∧ (∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ H)) ∧
    (∀ [DecidableRel H.Adj] (x y : W), x ≠ y →
      Fintype.card W ≤ H.degree x + H.degree y → H.Adj x y) := by
  obtain ⟨H,hle,hs,hclose⟩ := FLS.closure B r hr hB univ
  refine ⟨H,hle,hs.noCycle hr,?_⟩
  intro _ x y hne hdeg
  apply hclose x y hne
  simpa only [card_univ, ← neighborFinset_eq_filter,card_neighborFinset_eq_degree] using hdeg

theorem fls_local_closure {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) (r : ℕ)
    (hr : 3 ≤ r) (hB : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ B))
    (S : Finset W) (hs : S.card = r) :
    ∃ H : SimpleGraph W, B ≤ H ∧ ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∧
    (∀ [DecidableRel H.Adj] (x y : W), x ∈ S → y ∈ S → x ≠ y →
      r ≤ (S.filter (H.Adj x)).card + (S.filter (H.Adj y)).card → H.Adj x y) := by
  obtain ⟨H,hle,hno,hclose⟩ := FLS.closure B r hr hB S
  refine ⟨H,hle,?_,?_⟩
  case refine_2 => intro _ x y _ _ hne hdeg; exact hclose x y hne (hs ▸ hdeg)
  intro hcl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨f,hmem,hi⟩ := pick_vertices (le_of_eq hs.symm) x
  apply hno r le_rfl f ⟨hmem,hi,?_⟩
  · exact hcl _ (hmem _ (by omega)) _ (hmem _ (by omega)) fun he => by
      have := hi _ _ (by omega) (by omega) he
      omega
  · intro i hi'
    exact hcl _ (hmem _ (by omega)) _ (hmem _ (by omega)) fun he => by
      have := hi _ _ (by omega) (by omega) he
      omega


end C11Stability

end

/-! ## 8. The critical two-clique cover -/

section
/-!
At the critical order, split the vertices between two cliques of opposite
colors. A vertex of the first part may also belong to a tied degree class.
For it we need only that its nonedges inside the part close locally on
every set of order 2k+1 containing that part.
-/

namespace C11Stability
open SimpleGraph Finset
namespace Cover

variable {W : Type} [DecidableEq W] {k s r : ℕ}
    {B G : SimpleGraph W} [DecidableRel B.Adj] [DecidableRel G.Adj]
    {P Q X Y : Finset W}

def Closes (B : SimpleGraph W) [DecidableRel B.Adj] (P : Finset W) (k : ℕ) :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.Adj x y ∨
    (k+1 ≤ (P.filter (B.Adj x)).card ∧ k+1 ≤ (P.filter (B.Adj y)).card)

omit [DecidableEq W] in
private theorem deg_mono {H : SimpleGraph W} [DecidableRel H.Adj]
    (hle : B ≤ H) (hsub : X ⊆ P) (v : W) :
    (X.filter (B.Adj v)).card ≤ (P.filter (H.Adj v)).card := by
  apply card_le_card
  intro a ha
  obtain ⟨ha, he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hsub ha, hle he⟩

private theorem clique_deg (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.Adj x y)
    (hsub : P ⊆ X) {x : W} (hx : x ∈ P) :
    P.card - 1 ≤ (X.filter (B.Adj x)).card := by
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨hn,hy⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨hsub hy,h x hx y hy hn.symm⟩

/-- In any closed extension of the critical set, an exterior vertex
with at least s contacts sees every contacted vertex of the clique.
If one exterior vertex has more than s contacts, all contacts propagate. -/
theorem obstruction [Fintype W] (hk : 3 ≤ k)
    (hB : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ B))
    (hp : k+1 ≤ P.card) (hc : Closes B P k) (hd : Disjoint P Y)
    (hs : P.card+s = 2*k+1) (hy : Y.card = s)
    (he : ∀ y ∈ Y, s ≤ (P.filter (B.Adj y)).card) :
    ∀ y ∈ Y, ∀ z ∈ Y, P.filter (B.Adj y) ⊆ P.filter (B.Adj z) ∧
      (P.filter (B.Adj y)).card ≤ s := by
  let S := P ∪ Y
  have size : S.card = 2*k+1 := by unfold S; rw [card_union_of_disjoint hd, hy,hs]
  obtain ⟨H,leH,no,cl⟩ := fls_local_closure B _ (by omega) hB S size
  classical
  have p : P ⊆ S := subset_union_left
  have q : Y ⊆ S := subset_union_right
  have pc : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y := by
    intro x hx y hy' ne
    rcases hc x hx y hy' ne with e|⟨e₁,e₂⟩
    · exact leH e
    exact cl x y (p hx) (p hy') ne (by
      have := deg_mono leH p x
      have := deg_mono leH p y
      omega)
  have pd (x) (hx : x ∈ P) := clique_deg pc p hx
  have yd (y) (hy' : y ∈ Y) := (he y hy').trans (deg_mono leH p y)
  have ne (x) (hx : x ∈ P) (y) (hy' : y ∈ Y) : x ≠ y :=
    fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy')
  have raise (x) (hx : x ∈ P) (y) (hy' : y ∈ Y) (adj : H.Adj x y) : P.card ≤ (S.filter (H.Adj x)).card := by
    have less : insert y (P.erase x) ⊆ S.filter (H.Adj x) := by
      apply insert_subset (mem_filter.mpr ⟨q hy',adj⟩)
      intro a ha
      obtain ⟨na,ha⟩ := mem_erase.mp ha
      exact mem_filter.mpr ⟨p ha,pc _ hx _ ha na.symm⟩
    have ny : y ∉ P.erase x := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hy'
    have := card_le_card less
    rw [card_insert_of_notMem ny,card_erase_of_mem hx] at this
    omega
  have cap (y) (hy' : y ∈ Y) : (S.filter (H.Adj y)).card ≤ s := by
    by_contra! big
    have all (x) (hx : x ∈ P) : H.Adj x y :=
      cl x y (p hx) (q hy') (ne _ hx _ hy') (by have := pd _ hx; omega)
    have raised (x) (hx : x ∈ P) := raise x hx y hy' (all x hx)
    have full (x) (hx : x ∈ P) (z) (hz : z ∈ Y) : H.Adj x z :=
      cl _ _ (p hx) (q hz) (ne _ hx _ hz) (by
        have := raised _ hx
        have := yd _ hz
        omega)
    have high (z) (hz : z ∈ Y) : P.card ≤ (S.filter (H.Adj z)).card :=
      card_le_card fun x hx => mem_filter.mpr ⟨p hx,(full _ hx _ hz).symm⟩
    apply no
    intro a ha b hb ab
    apply cl a b ha hb ab
    have ge (z) (hz : z ∈ S) : P.card ≤ (S.filter (H.Adj z)).card :=
      (mem_union.mp hz).elim (raised z) (high z)
    have := ge a ha
    have := ge b hb
    omega
  have eq (z) (hz : z ∈ Y) : P.filter (B.Adj z) = S.filter (H.Adj z) := by
    apply eq_of_subset_of_card_le _ ((cap _ hz).trans (he _ hz))
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨p hx,leH e⟩
  intro y hy' z hz
  refine ⟨?_,(deg_mono leH p y).trans (cap _ hy')⟩
  rw [eq z hz]
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  have ht := raise x hx y hy' (leH e).symm
  exact mem_filter.mpr ⟨p hx,(cl _ _ (p hx) (q hz) (ne _ hx _ hz)
    (by have := yd _ hz; omega)).symm⟩

/-- Fewer than s external vertices can have more than s contacts. -/
theorem low_set [Fintype W] (hk : 3 ≤ k)
    (hB : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ B))
    (hp : k+1 ≤ P.card) (hc : Closes B P k) (hd : Disjoint P Q)
    (hs : P.card+s = 2*k+1) (hq : Q.card = k+s) (pos : 1 ≤ s) :
    ∃ Y ⊆ Q, Y.card = k+1 ∧ ∀ y ∈ Y, (P.filter (B.Adj y)).card ≤ s := by
  let high (y : W) := s < (P.filter (B.Adj y)).card
  have small : (Q.filter high).card < s := by
    by_contra! h
    obtain ⟨Y,hY,hcY⟩ := exists_subset_card_eq h
    have sub := hY.trans (filter_subset _ _)
    have ext (y) (hy : y ∈ Y) : s < (P.filter (B.Adj y)).card := (mem_filter.mp (hY hy)).2
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Y.card by omega)
    exact (ext _ hz).not_ge (obstruction hk hB hp hc (hd.mono_right sub) hs hcY
      (fun y hy => (ext y hy).le) z hz z hz).2
  have sum := card_filter_add_card_filter_not (s := Q) high
  obtain ⟨Y,hY,hcY⟩ := exists_subset_card_eq
    (show k+1 ≤ (Q.filter fun y => ¬ high y).card by omega)
  exact ⟨Y,hY.trans (filter_subset _ _),hcY,fun _ hy => not_lt.mp (mem_filter.mp (hY hy)).2⟩

omit [DecidableEq W] in
/-- The critical (k+1) by (k+1) rectangle. The row lower bound and
the column upper bound have identical totals. -/
private theorem exact_columns (hxy : X.card = Y.card)
    (row : ∀ x ∈ X, s ≤ (Y.filter (B.Adj x)).card)
    (col : ∀ y ∈ Y, (X.filter (B.Adj y)).card ≤ s) :
    ∀ y ∈ Y, s ≤ (X.filter (B.Adj y)).card := by
  have balance : ∑ x ∈ X, (Y.filter (B.Adj x)).card =
      ∑ y ∈ Y, (X.filter (B.Adj y)).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    by_cases e : B.Adj x y
    · simp [e,e.symm]
    · simp [e,mt Adj.symm e]
  intro y hy
  by_contra! h
  have h₁ : ∑ _x ∈ X, s ≤ ∑ x ∈ X, (Y.filter (B.Adj x)).card := sum_le_sum row
  have h₂ : ∑ y ∈ Y, (X.filter (B.Adj y)).card < ∑ _y ∈ Y, s :=
    sum_lt_sum col ⟨y,hy,h⟩
  rw [balance] at h₁
  have bad := h₁.trans_lt h₂
  simp [hxy] at bad

theorem impossible [Fintype W] (hk : 3 ≤ k)
    (hB : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ B))
    (hp : k+1 ≤ P.card) (hc : Closes B P k) (hd : Disjoint P Q)
    (hs : P.card+s = 2*k+1) (hbig : 2 ≤ s) (hkr : r+s = k+1)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (cx : X.card = k+1) (cy : Y.card = k+1)
    (hxlow : ∀ x ∈ X, (Q.filter (G.Adj x)).card ≤ r)
    (hylow : ∀ y ∈ Y, (P.filter (B.Adj y)).card ≤ s) : False := by
  have row (x) (ex : x ∈ X) : s ≤ (Y.filter (B.Adj x)).card := by
    have sub : (Y.filter fun y => ¬ B.Adj x y) ⊆ Q.filter (G.Adj x) := by
      intro y ey
      obtain ⟨ey,ne⟩ := mem_filter.mp ey
      have neq : x ≠ y := fun e => disjoint_left.mp hd (hx ex) (e.symm ▸ hy ey)
      exact mem_filter.mpr ⟨hy ey,(hcov x y neq).resolve_left ne⟩
    have := (card_le_card sub).trans (hxlow x ex)
    have := card_filter_add_card_filter_not (s := Y) (B.Adj x)
    omega
  have col (y) (ey : y ∈ Y) : (X.filter (B.Adj y)).card ≤ s :=
    (deg_mono (B := B) le_rfl hx y).trans (hylow y ey)
  have all (y) (ey : y ∈ Y) : s ≤ (P.filter (B.Adj y)).card :=
    (exact_columns (cx.trans cy.symm) row col y ey).trans (deg_mono le_rfl hx y)
  obtain ⟨y,ey⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨x,ex,nxy⟩ : ∃ x ∈ X, ¬ B.Adj y x := by
    by_contra! hh
    have hsub : X ⊆ X.filter (B.Adj y) := fun x ex => mem_filter.mpr ⟨ex,hh x ex⟩
    have := (card_le_card hsub).trans (col y ey)
    omega
  obtain ⟨z,ez⟩ := card_pos.mp (show 0 < (Y.filter (B.Adj x)).card by
    have := row x ex
    omega)
  obtain ⟨ez,exz⟩ := mem_filter.mp ez
  obtain ⟨T,subT,tY,ct⟩ := exists_subsuperset_card_eq
    (show ({y,z} : Finset W) ⊆ Y from insert_subset ey (singleton_subset_iff.mpr ez))
    (show ({y,z} : Finset W).card ≤ s from Finset.card_le_two.trans hbig)
    (show s ≤ Y.card by omega)
  have e := obstruction hk hB hp hc (hd.mono_right (tY.trans hy)) hs ct
    (fun _ e => all _ (tY e)) z (subT (by simp)) y (subT (by simp))
  exact nxy (mem_filter.mp (e.1 (mem_filter.mpr ⟨hx ex,exz.symm⟩))).2


end Cover

open Cover

/-- Complementary cross edges and the two locally closable parts force a
long cycle. The colors may overlap after closure. -/
theorem fls_of_cover (k : ℕ) (hk : 3 ≤ k) (W : Type) [Fintype W] [DecidableEq W]
    (B G : SimpleGraph W) [DecidableRel B.Adj] [DecidableRel G.Adj]
    (hn : Fintype.card W = 3*k+1)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (P Q : Finset W) (hd : Disjoint P Q) (hu : P ∪ Q = Finset.univ)
    (hp : k+1 ≤ P.card) (hq : k+1 ≤ Q.card)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.Adj x y ∨
      (k+1 ≤ (P.filter (B.Adj x)).card ∧ k+1 ≤ (P.filter (B.Adj y)).card))
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y) :
    ∃ l : ℕ, 2*k+1 ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ G) := by
  by_contra h
  have nb (l : ℕ) (hl : 2*k+1 ≤ l) (e : cycleGraph l ⊑ B) : False :=
    h ⟨l,hl,Or.inl e⟩
  have ng (l : ℕ) (hl : 2*k+1 ≤ l) (e : cycleGraph l ⊑ G) : False :=
    h ⟨l,hl,Or.inr e⟩
  have c : P.card + Q.card = 3*k+1 := by
    rw [← card_union_of_disjoint hd,hu,card_univ,hn]
  let r := P.card-k
  let s := Q.card-k
  have pc : Closes B P k := hP
  have qc : Closes G Q k := fun x hx y hy ne => Or.inl (hQ x hx y hy ne)
  have hr : Q.card+r = 2*k+1 := by unfold r; omega
  have hs : P.card+s = 2*k+1 := by unfold s; omega
  obtain ⟨X,hx,cx,dx⟩ := low_set hk ng hq qc hd.symm hr (by omega) (by omega)
  obtain ⟨Y,hy,cy,dy⟩ := low_set hk nb hp pc hd hs (by omega) (by omega)
  by_cases big : 2 ≤ s
  · exact impossible hk nb hp pc hd hs big (by omega : r+s = k+1) hcov hx hy cx cy dx dy
  exact impossible hk ng hq qc hd.symm hr (by omega) (by omega : s+r = k+1)
    (fun x y ne => (hcov x y ne).symm) hy hx cy cx dy dx

end C11Stability

end

/-! ## 9. Minimum degree and a spanning path -/

section
open SimpleGraph Finset
namespace C11Stability.FLS

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A local minimum-degree test, by adding all missing edges on the chosen set. -/
theorem dirac_contra (G : SimpleGraph W) [DecidableRel G.Adj] (r : ℕ)
    (hr : 3 ≤ r) (hG : ∀ l : ℕ, r ≤ l → ¬ (cycleGraph l ⊑ G))
    (S : Finset W) (hs : r ≤ S.card)
    (hd : ∀ x ∈ S, S.card ≤ 2*(S.filter (G.Adj x)).card) : False := by
  classical
  obtain ⟨H,hle,hcl,hclose⟩ :=
    fls_local_closure G S.card (by omega) (fun l hl => hG l (hs.trans hl)) S rfl
  have hd' (x : W) (hx : x ∈ S) : S.card ≤ 2*(S.filter (H.Adj x)).card := by
    have h : S.filter (G.Adj x) ⊆ S.filter (H.Adj x) := by
      intro y hy
      obtain ⟨hys,ha⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hys,hle ha⟩
    exact (hd _ hx).trans (Nat.mul_le_mul_left 2 (card_le_card h))
  apply hcl
  intro x hx y hy hne
  apply hclose x y hx hy hne
  have := hd' _ hx
  have := hd' _ hy
  omega

theorem dirac_cycle (G : SimpleGraph W) [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n)
    (hW : Fintype.card W = n) (hd : ∀ x : W, n ≤ 2*G.degree x) :
    cycleGraph n ⊑ G := by
  by_contra hno
  apply dirac_contra G n hn _ univ (by rw [card_univ, hW])
  · intro x _
    simpa only [card_univ,hW,← neighborFinset_eq_filter,card_neighborFinset_eq_degree] using hd x
  · intro l hl hc
    obtain ⟨c⟩ := hc
    have hle := Fintype.card_le_of_injective c c.injective
    rw [Fintype.card_fin,hW] at hle
    exact hno ((le_antisymm hl hle).symm ▸ (show cycleGraph l ⊑ G from ⟨c⟩))

omit [DecidableEq W] in
/-- Adjoin a universal vertex, use the minimum-degree test, and remove that vertex. -/
theorem spanning_seq (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ)
    (hk : 3 ≤ k) (hn : Fintype.card W = 3*k+1) (hdeg : ∀ x : W, 2*G.degree x = 3*k) :
    ∃ f : ℕ → W, Seq G univ (3*k+1) f := by
  classical
  let m := 3*k+2
  let rel : Option W → Option W → Prop
    | some x, some y => G.Adj x y
    | _, _ => True
  let H := fromRel rel
  have hm : Fintype.card (Option W) = m := by rw [Fintype.card_option,hn]
  have hd (x : Option W) : m ≤ 2*H.degree x := by
    rw [← card_neighborFinset_eq_degree]
    cases x with
    | none =>
      have hsub : (univ : Finset W).image some ⊆ H.neighborFinset none := by
        intro a ha
        obtain ⟨v,_,rfl⟩ := mem_image.mp ha
        exact (mem_neighborFinset ..).mpr ((fromRel_adj ..).mpr ⟨by simp,Or.inl trivial⟩)
      have hle := card_le_card hsub
      rw [card_image_of_injective _ (Option.some_injective W),card_univ] at hle
      unfold m
      omega
    | some x =>
      have hsub : insert none ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact (mem_neighborFinset ..).mpr ((fromRel_adj ..).mpr ⟨by simp,Or.inl trivial⟩)
        obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
        have ha := (mem_neighborFinset ..).mp hv
        exact (mem_neighborFinset ..).mpr ((fromRel_adj ..).mpr
          ⟨fun he => ha.ne (Option.some.inj he),Or.inl ha⟩)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective W),
        card_neighborFinset_eq_degree] at hle
      have := hdeg x
      unfold m
      omega
  obtain ⟨g,hinj,hadj,hclose⟩ := cycle_repr (show 2 ≤ m by unfold m; omega)
    (dirac_cycle H (by unfold m; omega) hm hd)
  have hg : (range m).image g = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn,card_range,hm]
    exact fun i hi j hj => hinj _ _ (mem_range.mp hi) (mem_range.mp hj)
  obtain ⟨a,ha,he⟩ := mem_image.mp (show none ∈ (range m).image g by rw [hg]; simp)
  have hab := mem_range.mp ha
  let p := fun i : ℕ => if a+1+i < m then a+1+i else a+1+i-m
  have hp (i) (hi : i < m) : p i < m := by unfold p; split <;> omega
  have hrot (i) (hi : i < m-1) : g (p i) ≠ none := by
    intro h
    have hia := hinj _ _ (hp i (by omega)) hab (h.trans he.symm)
    unfold p at hia
    split at hia <;> omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  let f := fun i => (g (p i)).getD w
  have hf (i) (hi : i < m-1) : g (p i) = some (f i) := by
    have hne := hrot i hi
    unfold f
    cases h : g (p i) with
    | none => exact (hne h).elim
    | some x => rfl
  have hval : m = 3*k+2 := rfl
  refine ⟨f,fun i _ => mem_univ _,?_,?_⟩
  · intro i j hi hj heq
    have hpair := hinj _ _ (hp i (by omega)) (hp j (by omega))
      ((hf i (by omega)).trans ((congrArg some heq).trans (hf j (by omega)).symm))
    unfold p at hpair
    split at hpair <;> split at hpair <;> omega
  · intro i hi
    have e : H.Adj (g (p i)) (g (p (i+1))) := by
      by_cases hlt : p i + 1 < m
      · rw [show p (i+1) = p i + 1 by unfold p at *; split at hlt <;> split <;> omega]
        exact hadj _ hlt
      · have hb := hp i (by omega)
        have hzero : p (i+1) = 0 := by
          unfold p at hlt ⊢
          split at hlt <;> split <;> omega
        rw [show p i = m-1 by omega,hzero]
        exact hclose
    rw [hf i (by omega),hf (i+1) (by omega)] at e
    rcases ((fromRel_adj ..).mp e).2 with hj|hj
    · exact hj
    · exact (show G.Adj (f (i+1)) (f i) from hj).symm

end C11Stability.FLS

end

/-! ## 10. The regular case -/

section
/-!
# The regular case of the circumference bound

On 2d+1 vertices of degree d, the two endpoints of a spanning path
account for all 2d gaps. If there is no cycle of order 2d or more, their
neighbourhoods along the path have to be consecutive. The middle vertex
is then adjacent to all other vertices, contradicting regularity.
-/

open SimpleGraph Finset

namespace C11Stability.FLS

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
  [DecidableRel G.Adj] {d r : ℕ} {f : ℕ → W}

/-- Label gap i by the first endpoint if it meets i+1 and by the last
endpoint if it meets i. A change from last to first would give a cycle
omitting just one vertex. -/
private theorem regular_split (hr : 3 ≤ r) (hb : r ≤ 2*d)
    (hs : Short G univ r) (p : Seq G univ (2*d+1) f)
    (ht : (range (2*d+1)).image f = univ) (hdeg : ∀ x, G.degree x = d) :
    (∀ i, i < d → G.Adj (f 0) (f (i+1))) ∧
      (∀ j, d ≤ j → j < 2*d → G.Adj (f (2*d)) (f j)) := by
  let X := (range (2*d)).filter fun i => G.Adj (f 0) (f (i+1))
  let Y := (range (2*d)).filter fun i => G.Adj (f (2*d)) (f i)
  obtain ⟨_, _, hx, hy⟩ := seq_gap_counts (by omega) p
  rw [ht, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hdeg] at hx hy
  have cx : X.card = d := hx.symm
  have cy : Y.card = d := hy.symm
  have hd : Disjoint X Y := hs.gap_disjoint hr p (by omega)
  have cover : X ∪ Y = range (2*d) := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hd, cx, cy, card_range]
    omega
  have either (i : ℕ) (hi : i < 2*d) : i ∈ X ∨ i ∈ Y :=
    mem_union.mp (cover.symm ▸ mem_range.mpr hi)
  have tail (i j : ℕ) (eq : i ∈ Y) (h : i ≤ j) (hj : j < 2*d) : j ∈ Y := by
    induction j, h using Nat.le_induction with
    | base => exact eq
    | succ j _ ih =>
      refine (either _ hj).resolve_left fun tx => ?_
      exact hs.no_turn hr p j (j+1) (by omega) (by omega) (by omega)
        (mem_filter.mp tx).2 (mem_filter.mp (ih (by omega))).2
  have start : range d ⊆ X := by
    intro i hi
    have ti := mem_range.mp hi
    refine (either i (by omega)).resolve_right fun ty => ?_
    have sub : X ⊆ range i := by
      intro j tj
      have hj : j < 2*d := mem_range.mp (mem_filter.mp tj).1
      exact mem_range.mpr (lt_of_not_ge fun h => disjoint_left.mp hd tj (tail i j ty h hj))
    have := card_le_card sub
    rw [card_range] at this
    omega
  have ex := eq_of_subset_of_card_le start (by rw [cx, card_range])
  refine ⟨fun i hi => (mem_filter.mp (start (mem_range.mpr hi))).2, ?_⟩
  intro j hj bj
  have yj := (either j bj).resolve_left fun xj =>
    (not_lt.mpr hj) (mem_range.mp (ex.symm ▸ xj))
  exact (mem_filter.mp yj).2

omit [DecidableEq W] [DecidableRel G.Adj] in
/-- An edge jumping across the middle would yield the Hamiltonian order
0,…,i, j,…,2d, j−1,…,i+1. -/
private theorem regular_no_cross (hr : 3 ≤ r) (hb : r ≤ 2*d)
    (hs : Short G univ r) (p : Seq G univ (2*d+1) f)
    (hx : ∀ i, i < d → G.Adj (f 0) (f (i+1)))
    (hy : ∀ j, d ≤ j → j < 2*d → G.Adj (f (2*d)) (f j))
    (i j : ℕ) (hi : i < d) (hj : d < j) (bj : j < 2*d+1)
    (e : G.Adj (f i) (f j)) : False := by
  let b := 2*d+i+1-j
  have bi : i < b := by unfold b; omega
  have bt : b < 2*d := by unfold b; omega
  let q := fun a : ℕ => if a ≤ i then a else if a ≤ b then a+j-(i+1) else 2*d+i+1-a
  have bound (a : ℕ) (ha : a < 2*d+1) : q a < 2*d+1 := by
    unfold q b
    split_ifs <;> omega
  have q₀ : q 0 = 0 := if_pos (by omega)
  have q₁ : q (2*d+1-1) = i+1 := by unfold q; split_ifs <;> omega
  apply hs (2*d+1) (by omega) (fun a => f (q a))
  · refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
    · intro a c ha hc he
      have eq := p.inj _ _ (bound a ha) (bound c hc) he
      unfold q b at eq
      split_ifs at eq <;> omega
    · intro a ha
      have qa := bound a (by omega)
      have qa' := bound (a+1) ha
      rcases lt_trichotomy a i with ai|ai|ai
      · rw [show q (a+1) = q a+1 by unfold q; split_ifs <;> omega] at qa' ⊢
        exact p.adj _ qa'
      · subst a
        rw [show q i = i from if_pos le_rfl, show q (i+1) = j by unfold q; split_ifs <;> omega]
        exact e
      rcases lt_trichotomy a b with ab|ab|ab
      · rw [show q (a+1) = q a+1 by unfold q; split_ifs <;> omega] at qa' ⊢
        exact p.adj _ qa'
      · subst a
        rw [show q b = 2*d by unfold q b; split_ifs <;> omega,
          show q (b+1) = j-1 by unfold q b; split_ifs <;> omega]
        exact hy _ (by omega) (by omega)
      · rw [show q a = q (a+1)+1 by unfold q; split_ifs <;> omega] at qa ⊢
        exact (p.adj _ qa).symm
  · rw [q₀, q₁]
    exact (hx i hi).symm

/-- After deleting the middle vertex, each remaining vertex has only
d−1 possible neighbours in its own half. -/
private theorem regular_middle (hd : 0 < d)
    (ht : (range (2*d+1)).image f = univ)
    (hcard : Fintype.card W = 2*d+1) (hdeg : ∀ x, G.degree x = d)
    (sep : ∀ i j, i < d → d < j → j < 2*d+1 → G.Adj (f i) (f j) → False) : False := by
  have enumerated (w : W) : ∃ i, i < 2*d+1 ∧ f i = w := by
    have h : w ∈ (range (2*d+1)).image f := by rw [ht]; exact mem_univ _
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact ⟨i, mem_range.mp hi, e⟩
  have forced (i : ℕ) (S : Finset ℕ) (hi : i ∈ S) (hc : S.card ≤ d)
      (side : ∀ j, j < 2*d+1 → j ≠ d → G.Adj (f i) (f j) → j ∈ S) :
      G.Adj (f d) (f i) := by
    by_contra hn
    have sub : G.neighborFinset (f i) ⊆ S.image f := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := enumerated w
      have e := (G.mem_neighborFinset _ _).mp hw
      have ne : j ≠ d := by
        intro eq
        subst j
        exact hn e.symm
      exact mem_image.mpr ⟨j, side j hj ne e, rfl⟩
    have eq := eq_of_subset_of_card_le sub
      (card_image_le.trans (hc.trans (by rw [card_neighborFinset_eq_degree, hdeg])))
    exact G.notMem_neighborFinset_self (f i) (eq.symm ▸ mem_image_of_mem f hi)
  have cover : (univ : Finset W) ⊆ insert (f d) (G.neighborFinset (f d)) := by
    intro w _
    obtain ⟨i, hi, rfl⟩ := enumerated w
    rcases lt_trichotomy i d with h|h|h
    · apply mem_insert_of_mem
      apply (G.mem_neighborFinset _ _).mpr
      apply forced i (range d) (mem_range.mpr h) (by rw [card_range])
      intro j hj ne e
      exact mem_range.mpr (lt_of_not_ge fun le => sep i j h (lt_of_le_of_ne le ne.symm) hj e)
    · subst i
      exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply (G.mem_neighborFinset _ _).mpr
      apply forced i (Ico (d+1) (2*d+1)) (mem_Ico.mpr ⟨h, hi⟩) (by rw [Nat.card_Ico]; omega)
      intro j hj ne e
      have he : ¬ j < d := fun b => sep j i b h hi e.symm
      exact mem_Ico.mpr ⟨by omega, hj⟩
  have h := card_le_card cover
  rw [card_univ, hcard, card_insert_of_notMem (G.notMem_neighborFinset_self _),
    card_neighborFinset_eq_degree, hdeg] at h
  omega

theorem regular_case (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ)
    (hk : 3 ≤ k) (hn : Fintype.card W = 3*k+1)
    (hdeg : ∀ x : W, 2*G.degree x = 3*k)
    (hG : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ G)) : False := by
  obtain ⟨g, p⟩ := spanning_seq G k hk hn hdeg
  let t := G.degree (g 0)
  have ht : 2*t = 3*k := hdeg _
  have ht' : ∀ x, G.degree x = t := by
    intro x
    have := hdeg x
    omega
  rw [← ht] at p hn
  obtain ⟨sub, card, _, _⟩ := seq_gap_counts (by omega) p
  have cover := eq_of_subset_of_card_le sub (by rw [card_univ, hn, card])
  have hs := short_of_noCycle (by omega) hG univ
  obtain ⟨hx, hy⟩ := regular_split (by omega) (by omega) hs p cover ht'
  exact regular_middle (by omega) cover hn ht'
    (regular_no_cross (by omega) (by omega) hs p hx hy)


end C11Stability.FLS

end

/-! ## 11. Strict degree classes and ties -/

section
open SimpleGraph Finset
namespace C11Stability.FLS
variable {W : Type} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj] {k : ℕ} {A C : Finset W}

/-- The vertices of `A` see the whole of the complement of `C`. The vertices
in neither strict degree class have all their neighbors on this side. -/
structure Block (G : SimpleGraph W) [DecidableRel G.Adj] (A C : Finset W) (k : ℕ) : Prop where
  full : ∀ x ∈ A, ∀ y ∉ C, x ≠ y → G.Adj x y
  middle : ∀ x ∉ A, x ∉ C → 2 * ((Cᶜ : Finset W).filter (G.Adj x)).card = 3*k

omit [Fintype W] in
lemma full_degree {S : Finset W} {x : W} (hx : x ∈ S)
    (h : ∀ y ∈ S, x ≠ y → G.Adj x y) :
    S.card - 1 ≤ (S.filter (G.Adj x)).card := by
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨hne,hys⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨hys,h y hys (Ne.symm hne)⟩

/-- A small nonempty opposite strict class leaves at least the required
number of vertices and enough degree on this side to apply Dirac. -/
lemma Block.gap (h : Block G A C k) (hk : 3 ≤ k) (hn : Fintype.card W = 3*k+1)
    (hG : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ G)) (hc : C.card ≤ k) : C.card = 0 := by
  by_contra hne
  have hc' : (Cᶜ : Finset W).card = 3*k+1-C.card := by rw [card_compl,hn]
  apply dirac_contra G (2*k+1) (by omega) hG Cᶜ (by omega)
  intro x hx
  by_cases ha : x ∈ A
  · have hh := full_degree (G := G) hx fun y hy => h.full _ ha y (mem_compl.mp hy)
    omega
  · rw [h.middle x ha (mem_compl.mp hx)]
    omega

/-- A large strict class can be extended to a set of size `2*k+1`
with minimum degree at least half its size whenever the other class is small. -/
lemma Block.balance (h : Block G A C k) (hk : 3 ≤ k) (hn : Fintype.card W = 3*k+1)
    (hG : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ G))
    (hd : Disjoint A C) (ha : k+1 ≤ A.card) : k+1 ≤ C.card := by
  by_contra! hc
  have hc' : (Cᶜ : Finset W).card = 3*k+1-C.card := by rw [card_compl,hn]
  obtain ⟨U,hu,huc⟩ := exists_subset_card_eq ha
  have hu' : U ⊆ Cᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hd (hu hx))
  obtain ⟨S,hus,hsc,hs⟩ := exists_subsuperset_card_eq hu'
    (show U.card ≤ 2*k+1 by omega) (show 2*k+1 ≤ (Cᶜ : Finset W).card by omega)
  apply dirac_contra G (2*k+1) (by omega) hG S (by omega)
  intro x hx
  by_cases hxu : x ∈ U
  · have hh := full_degree (G := G) hx fun y hy => h.full _ (hu hxu) y (mem_compl.mp (hsc hy))
    omega
  · have hsub : U ⊆ S.filter (G.Adj x) := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; contradiction
      exact mem_filter.mpr ⟨hus hy,(h.full _ (hu hy) _ (mem_compl.mp (hsc hx)) hne).symm⟩
    have := card_le_card hsub
    omega

/-- A strict class and the entire tied class can form the first part of the
clique argument, since the only missing pairs have two large local degrees. -/
lemma Block.closes (h : Block G A C k) (hk : 3 ≤ k) :
    ∀ x ∈ (Cᶜ : Finset W), ∀ y ∈ (Cᶜ : Finset W), x ≠ y →
    G.Adj x y ∨ (k+1 ≤ ((Cᶜ : Finset W).filter (G.Adj x)).card ∧
      k+1 ≤ ((Cᶜ : Finset W).filter (G.Adj y)).card) := by
  intro x hx y hy hne
  by_cases hxa : x ∈ A
  · exact Or.inl (h.full _ hxa _ (mem_compl.mp hy) hne)
  by_cases hya : y ∈ A
  · exact Or.inl (h.full _ hya _ (mem_compl.mp hx) hne.symm).symm
  have := h.middle _ hxa (mem_compl.mp hx)
  have := h.middle _ hya (mem_compl.mp hy)
  right
  constructor <;> omega

/-- After two closures a counterexample would have to be regular. -/
theorem regular_of_blocks {H : SimpleGraph W} [DecidableRel H.Adj] (hk : 3 ≤ k)
    (hn : Fintype.card W = 3*k+1) (hcov : ∀ x y, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hG : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ G))
    (hH : ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ H))
    (hd : Disjoint A C) (hg : Block G A C k) (hh : Block H C A k) :
    ∀ x, 2*G.degree x = 3*k := by
  by_cases ha : k+1 ≤ A.card
  · have hc := hg.balance hk hn hG hd ha
    have hsub : A ⊆ Cᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hd hx)
    have hcomp : Disjoint (Cᶜ : Finset W) C :=
      disjoint_left.mpr fun _ hx => mem_compl.mp hx
    have hcl (x) (hx : x ∈ C) (y) (hy : y ∈ C) (hne : x ≠ y) : H.Adj x y :=
      hh.full x hx y (disjoint_left.mp hd.symm hy) hne
    obtain ⟨l,hl,hl'⟩ := fls_of_cover k hk W G H hn hcov Cᶜ C hcomp (by ext x; by_cases hx : x ∈ C <;> simp [hx])
      (ha.trans (card_le_card hsub)) hc (hg.closes hk) hcl
    exact False.elim (hl'.elim (hG l hl) (hH l hl))
  · have hc : C.card ≤ k := by
      by_contra! hc
      exact ha (hh.balance hk hn hH hd.symm hc)
    have hca := card_eq_zero.mp (hh.gap hk hn hH (by omega))
    have hcc := card_eq_zero.mp (hg.gap hk hn hG hc)
    subst A C
    intro x
    simpa only [compl_empty, ← neighborFinset_eq_filter,card_neighborFinset_eq_degree]
      using hg.middle x (by simp) (by simp)


variable {H : SimpleGraph W} [DecidableRel H.Adj]

omit [DecidableEq W] in
/-- Vertices whose degree did not increase during closure retained their
entire original neighborhoods. -/
lemma same_neighbors (h : G ≤ H) {x : W} (he : G.degree x = H.degree x) :
    ∀ y, H.Adj x y → G.Adj x y := by
  have hsub : G.neighborFinset x ⊆ H.neighborFinset x := by
    intro y hy
    exact (mem_neighborFinset ..).mpr (h ((mem_neighborFinset ..).mp hy))
  have heq : G.neighborFinset x = H.neighborFinset x :=
    eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,he])
  intro y hy
  rw [← mem_neighborFinset,heq]
  exact (mem_neighborFinset ..).mpr hy

def Closed (G : SimpleGraph W) [DecidableRel G.Adj] : Prop :=
  ∀ x y : W, x ≠ y → Fintype.card W ≤ G.degree x + G.degree y → G.Adj x y

theorem blocks_of_closure (hn : Fintype.card W = 3*k+1) (hG : Closed G) (hH : Closed H)
    (hle : Gᶜ ≤ H) :
    ∃ A C : Finset W, Disjoint A C ∧ Block G A C k ∧ Block H C A k := by
  let A := univ.filter (fun x => 3*k < 2*G.degree x)
  let C := univ.filter (fun x => x ∉ A ∧ 3*k < 2*H.degree x)
  have amem (x) : x ∈ A ↔ 3*k < 2*G.degree x := by simp [A]
  have cmem (x) : x ∈ C ↔ x ∉ A ∧ 3*k < 2*H.degree x := by simp [C]
  have hsum (x : W) : 3*k ≤ G.degree x + H.degree x := by
    have hge : Gᶜ.degree x ≤ H.degree x := degree_le_of_le hle
    rw [degree_compl,hn] at hge
    omega
  have tie (x) (ha : x ∉ A) (hc : x ∉ C) :
      2*G.degree x = 3*k ∧ 2*H.degree x = 3*k ∧ (∀ y, H.Adj x y → ¬ G.Adj x y) := by
    have hge := hsum x
    have hlo := mt (amem x).mpr ha
    have hhi : ¬ 3*k < 2*H.degree x := fun hh => hc ((cmem x).mpr ⟨ha,hh⟩)
    have he : Gᶜ.degree x = H.degree x := by rw [degree_compl,hn]; omega
    exact ⟨by omega,by omega,fun y hy => (compl_adj ..).mp (same_neighbors hle he y hy) |>.2⟩
  have fullA (x) (hx : x ∈ A) (y) (hy : y ∉ C) (hne : x ≠ y) : G.Adj x y := by
    have hx' := (amem x).mp hx
    have hy' : 3*k ≤ 2*G.degree y := by
      by_cases h : y ∈ A
      · exact ((amem y).mp h).le
      · exact (tie y h hy).1.ge
    exact hG _ _ hne (by omega)
  have fullC (x) (hx : x ∈ C) (y) (hy : y ∉ A) (hne : x ≠ y) : H.Adj x y := by
    have hx' := ((cmem x).mp hx).2
    have hy' := mt (amem y).mpr hy
    have := hsum y
    exact hH _ _ hne (by omega)
  refine ⟨A,C,disjoint_left.mpr fun x hx hc => ((cmem x).mp hc).1 hx,⟨fullA,?_⟩,⟨fullC,?_⟩⟩
  · intro x ha hc
    obtain ⟨he,_,hno⟩ := tie x ha hc
    have ht : (Cᶜ : Finset W).filter (G.Adj x) = G.neighborFinset x := by
      ext y
      rw [mem_filter,mem_compl,mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨fun hy => hno y (fullC y hy x ha h.ne.symm).symm h,h⟩⟩
    rw [ht,card_neighborFinset_eq_degree,he]
  · intro x hc ha
    obtain ⟨_,he,hno⟩ := tie x ha hc
    have ht : (Aᶜ : Finset W).filter (H.Adj x) = H.neighborFinset x := by
      ext y
      rw [mem_filter,mem_compl,mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨fun hy => hno y h (fullA y hy x hc h.ne.symm).symm,h⟩⟩
    rw [ht,card_neighborFinset_eq_degree,he]

end C11Stability.FLS

end

/-! ## 12. The complementary circumference bound -/

section
open SimpleGraph Finset
namespace C11Stability
namespace FLS

/-- The circumference bound at order exactly `3*k+1`. Closing the first
color can only shrink its complement. Close that complement as well, and
use the two resulting degree classes to force regularity. -/
theorem exact_order (k : ℕ) (hk : 3 ≤ k) (W : Type) [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hn : Fintype.card W = 3*k+1) :
    ∃ l : ℕ, 2*k+1 ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ Bᶜ) := by
  classical
  by_contra hno
  have hB (l : ℕ) (hl : 2*k+1 ≤ l) : ¬ (cycleGraph l ⊑ B) :=
    fun e => hno ⟨l,hl,Or.inl e⟩
  obtain ⟨G,hle,hG,hgc⟩ := fls_closure B _ (by omega) hB
  have hcomp (l : ℕ) (hl : 2*k+1 ≤ l) : ¬ (cycleGraph l ⊑ Gᶜ) := by
    rintro ⟨c⟩
    exact hno ⟨l,hl,Or.inr ⟨(Copy.ofLE Gᶜ Bᶜ (compl_le_compl hle)).comp c⟩⟩
  obtain ⟨H,hge,hH,hhc⟩ := fls_closure Gᶜ _ (by omega) hcomp
  have hcov (x y : W) (hne : x ≠ y) : G.Adj x y ∨ H.Adj x y := by
    by_cases he : G.Adj x y
    · exact Or.inl he
    · exact Or.inr (hge ((compl_adj ..).mpr ⟨hne,he⟩))
  have cg : Closed G := fun x y => hgc x y
  have ch : Closed H := fun x y => hhc x y
  obtain ⟨A,C,hd,hg,hh⟩ := blocks_of_closure hn cg ch hge
  exact regular_case G k hk hn (regular_of_blocks hk hn hcov hG hH hd hg hh) hG

theorem lift_cycle {W : Type} {B : SimpleGraph W} {S : Set W} {l : ℕ}
    (h : cycleGraph l ⊑ B.induce S) : cycleGraph l ⊑ B := by
  obtain ⟨c⟩ := h
  exact ⟨⟨⟨fun i => (c i).val,fun {_ _} h => c.toHom.map_rel h⟩,
    fun _ _ he => c.injective (Subtype.ext he)⟩⟩

end FLS

/-- The complementary circumference bound used for two-color stability.
Only the order `3*k+1` is needed, so larger graphs are restricted first. -/
theorem fls_long_cycle (k : ℕ) (hk : 3 ≤ k) (W : Type) [Fintype W] [DecidableEq W]
    (B G : SimpleGraph W) (hn : 3*k+1 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v)) :
    ∃ l : ℕ, 2*k+1 ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ G) := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show 3*k+1 ≤ (univ : Finset W).card by
    rw [card_univ]; exact hn)
  have hd : G.induce (↑S : Set W) = (B.induce (↑S : Set W))ᶜ := by
    ext u v
    rw [compl_adj]
    change G.Adj u.val v.val ↔ u ≠ v ∧ ¬ B.Adj u.val v.val
    constructor
    · exact fun h => ⟨fun he => h.ne (congrArg Subtype.val he),
        fun hb => hdisj _ _ ⟨hb,h⟩⟩
    · exact fun h => (hcov _ _ (fun he => h.1 (Subtype.ext he))).resolve_left h.2
  obtain ⟨l,hl,he⟩ := FLS.exact_order k hk S (B.induce (↑S : Set W)) (by simpa using hS)
  rw [← hd] at he
  exact ⟨l,hl,he.imp FLS.lift_cycle FLS.lift_cycle⟩

end C11Stability

end

/-! ## 13. The least threshold and the witness on 3k vertices -/

section
/-!
The two-colour threshold counts orders from which every colouring avoiding
the specified odd cycle has a bipartite colour. A coarse Ramsey induction
ensures that the minimum exists independently of any stability result.
-/

open SimpleGraph Finset
namespace C11Stability

/-- Every admissible complete colouring from order `n` onward has a bipartite colour. -/
def Threshold (k n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W),
    n ≤ Fintype.card W →
    (∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v) →
    (∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v)) →
    ¬ (cycleGraph (2*k+1) ⊑ B) → ¬ (cycleGraph (2*k+1) ⊑ G) →
    B.Colorable 2 ∨ G.Colorable 2

/-- Least threshold. Nonemptiness in the stated range is proved below. -/
noncomputable def m₀ (k : ℕ) : ℕ := sInf {n | Threshold k n}

namespace Sharp

variable {W : Type} {B G : SimpleGraph W} {a b k : ℕ} {S T : Finset W}

private def HasClique (B : SimpleGraph W) (S : Finset W) (a : ℕ) : Prop :=
  ∃ A : Finset W, A ⊆ S ∧ A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → B.Adj x y

private theorem HasClique.empty : HasClique B S 0 :=
  ⟨∅, empty_subset _, card_empty, by simp⟩

private theorem HasClique.mono (h : HasClique B T a) (sub : T ⊆ S) : HasClique B S a := by
  obtain ⟨A, hA, hcard, adj⟩ := h
  exact ⟨A, hA.trans sub, hcard, adj⟩

private theorem HasClique.grow [DecidableEq W] (h : HasClique B T a)
    (sub : T ⊆ S) {v : W} (hv : v ∈ S) (step : ∀ w ∈ T, B.Adj v w) :
    HasClique B S (a+1) := by
  obtain ⟨A, hA, hc, adj⟩ := h
  have out : v ∉ A := fun h => (step _ (hA h)).ne rfl
  refine ⟨insert v A, insert_subset hv (hA.trans sub), by rw [card_insert_of_notMem out, hc], ?_⟩
  intro x hxi y hyi hxy
  rcases mem_insert.mp hxi with rfl | hx
  · exact step _ (hA ((mem_insert.mp hyi).resolve_left (Ne.symm hxy)))
  rcases mem_insert.mp hyi with rfl | hy
  · exact (step _ (hA hx)).symm
  exact adj _ hx _ hy hxy

/-- Exponential Ramsey bound by splitting the remaining vertices at one vertex. -/
private theorem coarseRamsey [DecidableEq W]
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (d : ℕ) (sum : a+b ≤ d) (size : 2^d ≤ S.card) :
    HasClique B S a ∨ HasClique G S b := by
  classical
  induction d generalizing a b S with
  | zero =>
    left
    rw [show a = 0 by omega]
    exact .empty
  | succ d ih =>
    cases a with
    | zero => exact Or.inl .empty
    | succ a =>
      cases b with
      | zero => exact Or.inr .empty
      | succ b =>
        rw [pow_succ] at size
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by
          have : 0 < 2^d := by positivity
          omega)
        let P := (S.erase x).filter (B.Adj x)
        let Q := (S.erase x).filter (fun y => ¬ B.Adj x y)
        have subP : P ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
        have subQ : Q ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
        have total : P.card + Q.card = S.card - 1 :=
          (card_filter_add_card_filter_not (s := S.erase x) (B.Adj x)).trans
            (card_erase_of_mem hx)
        by_cases hP : 2^d ≤ P.card
        · rcases ih (a := a) (b := b+1) (by omega) hP with h | h
          · exact Or.inl (h.grow subP hx fun _ hy => (mem_filter.mp hy).2)
          · exact Or.inr (h.mono subP)
        · have hQ : 2^d ≤ Q.card := by omega
          rcases ih (a := a+1) (b := b) (by omega) hQ with h | h
          · exact Or.inl (h.mono subQ)
          · refine Or.inr (h.grow subQ hx ?_)
            intro y hy
            obtain ⟨hy', hxy⟩ := mem_filter.mp hy
            exact (hcov x y (mem_erase.mp hy').1.symm).resolve_left hxy

private theorem HasClique.cycle (h : HasClique B S a) (ha : 2 ≤ a) :
    cycleGraph a ⊑ B := by
  obtain ⟨A, _, hc, adj⟩ := h
  obtain ⟨x, _⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨f, hf, inj⟩ := pick_vertices hc.ge x
  apply cycle_nat ha f inj
  · intro i hi
    exact adj _ (hf i (by omega)) _ (hf (i+1) hi)
      (fun e => by have := inj _ _ (by omega) hi e; omega)
  · exact adj _ (hf (a-1) (by omega)) _ (hf 0 (by omega))
      (fun e => by have := inj (a-1) 0 (by omega) (by omega) e; omega)

end Sharp

/-- This minimum exists even before proving the sharp stability bound. -/
theorem threshold_nonempty (k : ℕ) (hk : 3 ≤ k) : {n | Threshold k n}.Nonempty := by
  refine ⟨2^((2*k+1)+(2*k+1)), ?_⟩
  intro W _ _ B G hn hcov _ hB hG
  have size : 2^((2*k+1)+(2*k+1)) ≤ (univ : Finset W).card := by simpa using hn
  rcases Sharp.coarseRamsey (a := 2*k+1) (b := 2*k+1) hcov _ le_rfl size with h | h
  · exact (hB (h.cycle (by omega))).elim
  · exact (hG (h.cycle (by omega))).elim

theorem m0_spec (k : ℕ) (hk : 3 ≤ k) : Threshold k (m₀ k) :=
  Nat.sInf_mem (threshold_nonempty k hk)

theorem m0_le_of_threshold {k n : ℕ} (h : Threshold k n) : m₀ k ≤ n :=
  Nat.sInf_le (s := {n | Threshold k n}) h


namespace Sharp

variable {k : ℕ}

/-- The first `k` vertices form a clique complete to the last `2*k` vertices,
which form an independent set. -/
def splitGraph (k : ℕ) : SimpleGraph (Fin (3*k)) where
  Adj x y := x ≠ y ∧ (x.val < k ∨ y.val < k)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private theorem triangle {W : Type} {B : SimpleGraph W} {x y z : W}
    (xy : B.Adj x y) (yz : B.Adj y z) (zx : B.Adj z x) : ¬ B.Colorable 2 := by
  rintro ⟨c⟩
  have h₁ := c.valid xy
  have h₂ := c.valid yz
  have h₃ := c.valid zx
  omega

theorem split_not_bipartite (hk : 3 ≤ k) : ¬ (splitGraph k).Colorable 2 := by
  apply triangle (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩) (z := ⟨2, by omega⟩)
  all_goals simp only [splitGraph, ne_eq, Fin.mk.injEq]; omega

theorem complement_not_bipartite (hk : 3 ≤ k) : ¬ (splitGraph k)ᶜ.Colorable 2 := by
  apply triangle (x := ⟨k, by omega⟩) (y := ⟨k+1, by omega⟩) (z := ⟨k+2, by omega⟩)
  all_goals simp only [compl_adj, splitGraph, ne_eq, Fin.mk.injEq]; omega

/-- On a cycle each vertex from the independent side has a different cyclic
successor on the clique side. At most `k` vertices can come from either side. -/
theorem split_avoids (hk : 3 ≤ k) : ¬ (cycleGraph (2*k+1) ⊑ splitGraph k) := by
  intro h
  obtain ⟨f, inj, step, last⟩ := cycle_repr (by omega) h
  let succ (i : ℕ) := if i+1 < 2*k+1 then i+1 else 0
  have edge (i : ℕ) (hi : i < 2*k+1) : (splitGraph k).Adj (f i) (f (succ i)) := by
    unfold succ
    split
    · exact step _ (by omega)
    · rw [show i = 2*k+1-1 by omega]
      exact last
  let S := (range (2*k+1)).filter (fun i => (f i).val < k)
  let T := (range (2*k+1)).filter (fun i => ¬ (f i).val < k)
  have total : S.card + T.card = 2*k+1 :=
    (card_filter_add_card_filter_not (s := range (2*k+1)) (fun i => (f i).val < k)).trans
      (card_range _)
  have bound : S.card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun i => (f i).val)
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro i hi j hj e
      exact inj i j (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
        (Fin.ext e)
  rw [card_range] at bound
  have succBound : T.card ≤ S.card := by
    apply card_le_card_of_injOn succ
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, (edge i hi').2.resolve_left (mem_filter.mp hi).2⟩
      unfold succ
      split <;> omega
    · intro i hi j hj e
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      unfold succ at e
      split_ifs at e <;> omega
  omega

/-- The complement consists of a clique on `2*k` vertices and `k` isolates. -/
theorem complement_avoids (hk : 3 ≤ k) : ¬ (cycleGraph (2*k+1) ⊑ (splitGraph k)ᶜ) := by
  intro h
  obtain ⟨f, inj, step, last⟩ := cycle_repr (by omega) h
  have bound (i : ℕ) (hi : i < 2*k+1) : k ≤ (f i).val := by
    by_contra! bad
    by_cases hs : i+1 < 2*k+1
    · exact (step _ hs).2 ⟨(step _ hs).1, Or.inl bad⟩
    · rw [show i = 2*k+1-1 by omega] at bad
      exact last.2 ⟨last.1, Or.inl bad⟩
  have size : (range (2*k+1)).card ≤ (range (2*k)).card := by
    apply card_le_card_of_injOn (fun i => (f i).val - k)
    · intro i _
      apply mem_range.mpr
      have := (f i).isLt
      change (f i).val - k < 2*k
      omega
    · intro i hi j hj e
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have bi := bound i hi'
      have bj := bound j hj'
      change (f i).val - k = (f j).val - k at e
      exact inj i j hi' hj' (Fin.ext (by omega))
  rw [card_range, card_range] at size
  omega

end Sharp

/-- The construction on exactly `3*k` vertices refutes even the weak conclusion
that one colour is bipartite. -/
theorem sharpness (k : ℕ) (hk : 3 ≤ k) : ¬ Threshold k (3*k) := by
  intro h
  have cov : ∀ x y, x ≠ y → (Sharp.splitGraph k).Adj x y ∨ (Sharp.splitGraph k)ᶜ.Adj x y :=
    fun x y ne => or_iff_not_imp_left.mpr fun no => ⟨ne, no⟩
  rcases h _ (Sharp.splitGraph k) (Sharp.splitGraph k)ᶜ (by simp) cov
      (fun _ _ bad => bad.2.2 bad.1) (Sharp.split_avoids hk) (Sharp.complement_avoids hk)
      with h | h
  · exact Sharp.split_not_bipartite hk h
  · exact Sharp.complement_not_bipartite hk h

theorem m0_lower (k : ℕ) (hk : 3 ≤ k) : 3*k+1 ≤ m₀ k := by
  by_contra! h
  apply sharpness k hk
  intro W _ _ B G hn
  exact m0_spec k hk W B G (by omega)

theorem m0_eq_of_upper (k : ℕ) (hk : 3 ≤ k) (hu : Threshold k (3*k+1)) :
    m₀ k = 3*k+1 :=
  le_antisymm (m0_le_of_threshold hu) (m0_lower k hk)


end C11Stability

end

/-! ## 14. Exact stability and the eleven-cycle bounds -/

section
open SimpleGraph
namespace C11Stability

/-- For a graph and its complement the required circumference bound needs
no condition on components, cut vertices or density. -/
theorem fls_complement (k : ℕ) (hk : 3 ≤ k) (W : Type) [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hn : 3*k+1 ≤ Fintype.card W) :
    ∃ l : ℕ, 2*k+1 ≤ l ∧ (cycleGraph l ⊑ B ∨ cycleGraph l ⊑ Bᶜ) :=
  fls_long_cycle k hk W B Bᶜ hn
    (fun _ _ hn' => or_iff_not_imp_left.mpr fun he => ⟨hn',he⟩)
    (fun _ _ h => h.2.2 h.1)

/-- The two-color replacement for the dense graph step. Under simultaneous
avoidance, any nonbipartite color has circumference at most 2k, whatever
its edge count. -/
theorem short_of_nonbipartite_pair (k : ℕ) (hk : 3 ≤ k)
    (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G))
    (hnb : ¬ B.IsBipartite) :
    ∀ l : ℕ, 2*k+1 ≤ l → ¬ (cycleGraph l ⊑ B) :=
  fun l hl c => hnb (bipartite_of_long hk hcov hB hG ⟨l,hl,c⟩)

/-- The bipartite-color conclusion only, with no extra structure built
into the definition of the threshold. -/
theorem threshold_upper (k : ℕ) (hk : 3 ≤ k) : Threshold k (3*k+1) := by
  intro W _ _ B G hn hcov hdisj hB hG
  obtain ⟨l,hl,hc⟩ := fls_long_cycle k hk W B G hn hcov hdisj
  rcases hc with c|c
  · exact Or.inl (bipartite_of_long hk hcov hB hG ⟨l,hl,c⟩)
  · exact Or.inr (bipartite_of_long hk (fun u v h => (hcov u v h).symm) hG hB ⟨l,hl,c⟩)

theorem m0_eq_3k_add_one (k : ℕ) (hk : 3 ≤ k) : m₀ k = 3*k+1 :=
  m0_eq_of_upper k hk (threshold_upper k hk)

theorem m0_five : m₀ 5 = 16 := m0_eq_3k_add_one 5 (by omega)

/-- On every order from the sharp threshold onward, orient the bipartition
with the larger side first and recover the complementary star. -/
theorem universal_stability (k : ℕ) (hk : 3 ≤ k)
    (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (hn : 3*k+1 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph (2*k+1) ⊑ B)) (hG : ¬ (cycleGraph (2*k+1) ⊑ G)) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧
      P.card ≤ 2*k ∧ (Side B G P Q ∨ Side G B P Q) := by
  rcases threshold_upper k hk W B G hn hcov hdisj hB hG with b|g
  · obtain ⟨P,Q,hd,hu,ho,hp,side⟩ := partition_of_bipartite hk hn hcov hG b
    exact ⟨P,Q,hd,hu,ho,hp,Or.inl side⟩
  · obtain ⟨P,Q,hd,hu,ho,hp,side⟩ :=
      partition_of_bipartite hk hn (fun u v h => (hcov u v h).symm) hB g
    exact ⟨P,Q,hd,hu,ho,hp,Or.inr side⟩

theorem stability11 (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (hn : 16 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 11 ⊑ B)) (hG : ¬ (cycleGraph 11 ⊑ G)) :
    ∃ P Q : Finset W, Disjoint P Q ∧ P ∪ Q = Finset.univ ∧ Q.card ≤ P.card ∧
      P.card ≤ 10 ∧ (Side B G P Q ∨ Side G B P Q) :=
  universal_stability 5 (by omega) W B G hn hcov hdisj hB hG

theorem r_c11_c11_le_21 (W : Type) [Fintype W] [DecidableEq W] (B G : SimpleGraph W)
    (hn : 21 ≤ Fintype.card W)
    (hcov : ∀ u v : W, u ≠ v → B.Adj u v ∨ G.Adj u v)
    (hdisj : ∀ u v : W, ¬ (B.Adj u v ∧ G.Adj u v))
    (hB : ¬ (cycleGraph 11 ⊑ B)) (hG : ¬ (cycleGraph 11 ⊑ G)) : False := by
  obtain ⟨P,Q,hd,hu,ho,hp,_⟩ := stability11 W B G (by omega) hcov hdisj hB hG
  have h := Finset.card_union_of_disjoint hd
  rw [hu,Finset.card_univ] at h
  omega


end C11Stability

end
