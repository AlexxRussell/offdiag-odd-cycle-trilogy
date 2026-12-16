module

public import OffDiagTrilogy.C11CertSixteenData

@[expose] public section

/-! An antipodal chord on a 16-cycle. If there is no long odd cycle, vertices
1, 2, 14, 15 receive at most 22 incidences from the rim. No exterior vertex
can contribute two incidences to these four vertices. -/

open SimpleGraph Finset
namespace C11Extremal
set_option maxHeartbeats 1500000
namespace Cert.Sixteen

def possible (i : Fin 16) : Finset (Fin 16) :=
  univ.filter fun j => i ≠ j ∧
    (rim 16 i j = true ∨ (bits (row i)).testBit (key 16 i j) = false)

def outside (i j a b : ℕ) : Bool :=
  if a < 16 then
    if b < 16 then adjTest 16 [8] a b else a == i || a == j
  else b < 16 && (b == i || b == j)

theorem inside_checks : (∀ i ∈ focus, witnesses 16 [8] (row i) = true) ∧
    ∑ i ∈ focus, (possible i).card = 22 := by decide +kernel

theorem outside_checks : ∀ i ∈ focus, ∀ j ∈ focus, i < j →
    checkCycle 18 17 (outside i j) (pair i j) = true := by decide +kernel

variable {G : Graph} {S : VS} {f : Fin 16 → V}

theorem no_odd (h : ¬ LongOdd G S) {n : ℕ} :
    ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k :=
  fun k hk _ ho c => h ⟨k,hk,Nat.odd_iff.mpr ho,c⟩

theorem inside_bound [DecidableRel G.Adj] (c : Cyc G S f)
    (ch : G.Adj (f 0) (f 8)) (h : ¬ LongOdd G S) :
    crossEdges G (focus.image f) (verts f) ≤ 22 := by
  have h8 : 8 ∈ chords G f := (key_mem (i := (0 : Fin 16)) (j := 8)).mpr ⟨ch, rfl⟩
  have ht : ∀ k ∈ [8], k ∈ chords G f := by simpa using h8
  rw [crossEdges_eq_sum_deg, sum_image c.inj.injOn, ← inside_checks.2]
  apply sum_le_sum
  intro i hi
  change deg G (verts f) (f i) ≤ _
  rw [verts,deg_image G f c.inj]
  apply card_le_card
  intro j hj
  have ha := (mem_filter.mp hj).2
  have he : i ≠ j := fun h => ha.ne (congrArg f h)
  refine mem_filter.mpr ⟨mem_univ _,he,?_⟩
  by_cases hr : rim 16 i j = true
  · exact .inl hr
  · exact .inr (witnesses_sound (chords_safe c (no_odd h)) ht
      (inside_checks.1 _ hi) (key_mem.mpr ⟨ha,by simpa using hr⟩))

theorem adj_inside (c : Cyc G S f) (ch : G.Adj (f 0) (f 8)) (a b : Fin 16)
    (ha : adjTest 16 [8] a b = true) : G.Adj (f a) (f b) := by
  simp only [adjTest, Bool.or_eq_true, List.contains_iff_mem, List.mem_singleton] at ha
  rcases ha with hr | hk
  · rcases rim_eq.mp hr with h | h
    · rw [← h]; exact c.adj _
    · rw [← h]; exact (c.adj _).symm
  · rcases key_eq (i := a) (j := b) (a := 0) (b := 8) hk with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ch
    · exact ch.symm

theorem outside_pair (c : Cyc G S f) (ch : G.Adj (f 0) (f 8)) (h : ¬ LongOdd G S)
    {x : V} (hx : x ∈ S \ verts f) {i j : Fin 16} (hi : i ∈ focus) (hj : j ∈ focus)
    (lt : i < j) (ai : G.Adj x (f i)) (aj : G.Adj x (f j)) : False := by
  let F : ℕ → V := fun a => if h : a < 16 then f ⟨a,h⟩ else x
  have nx (k : Fin 16) : x ≠ f k := by
    intro he
    exact (mem_sdiff.mp hx).2 (he.symm ▸ vm _ _)
  have extAdj (a : Fin 16) (e : a.val = i.val ∨ a.val = j.val) : G.Adj x (f a) := by
    rcases e with e | e
    · exact Fin.ext e ▸ ai
    · exact Fin.ext e ▸ aj
  refine checkCycle_sound F ?_ ?_ ?_ (no_odd h) (outside_checks i hi j hj lt)
  · intro a ha b hb he
    unfold F at he
    split at he <;> split at he
    · exact congrArg (Fin.val : Fin 16 → ℕ) (c.inj he)
    · exact (nx _ he.symm).elim
    · exact (nx _ he).elim
    · omega
  · intro a _
    unfold F
    split
    · exact c.mem _
    · exact (mem_sdiff.mp hx).1
  · intro a ha b hb he
    by_cases ia : a < 16
    · by_cases ib : b < 16
      · simp only [outside,if_pos ia,if_pos ib] at he
        simpa only [F,dif_pos ia,dif_pos ib] using adj_inside c ch ⟨a,ia⟩ ⟨b,ib⟩ he
      · simp [outside,ia,ib] at he
        simpa only [F,dif_pos ia,dif_neg ib] using (extAdj ⟨a,ia⟩ he).symm
    · simp [outside,ia] at he
      simpa only [F,dif_neg ia,dif_pos he.1] using extAdj ⟨b,he.1⟩ he.2

theorem outside_bound [DecidableRel G.Adj] (c : Cyc G S f)
    (ch : G.Adj (f 0) (f 8)) (h : ¬ LongOdd G S) :
    crossEdges G (focus.image f) (S \ verts f) ≤ (S \ verts f).card * 1 := by
  rw [crossEdges_comm]
  apply cut_bound G
  intro x hx
  rw [deg_image G f c.inj,card_le_one]
  intro i hi j hj
  obtain ⟨hi,ai⟩ := mem_filter.mp hi
  obtain ⟨hj,aj⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (outside_pair c ch h hx hi hj lt ai aj).elim
  · exact eq
  · exact (outside_pair c ch h hx hj hi gt aj ai).elim

end Cert.Sixteen

open Cert.Sixteen

theorem sixteen_odd (G : Graph) [DecidableRel G.Adj] (S : VS)
    (hi : S.card ≤ 24) (hd : ∀ x ∈ S, 8 ≤ deg G S x)
    (f : Fin 16 → V) (c : Cyc G S f) (ch : G.Adj (f 0) (f 8)) : LongOdd G S := by
  by_contra h
  have lower : 32 ≤ crossEdges G (focus.image f) S := by
    rw [crossEdges_eq_sum_deg,sum_image c.inj.injOn]
    calc
      32 = ∑ _ ∈ focus, 8 := by decide +kernel
      _ ≤ _ := sum_le_sum fun i _ => hd _ (c.mem i)
  have eq := crossEdges_union_right (T1 := verts f) (T2 := S \ verts f)
    (S := focus.image f) G disjoint_sdiff
  rw [union_sdiff_of_subset c.sub] at eq
  have hc := card_sdiff_add_card_eq_card c.sub
  rw [vc c.inj] at hc
  have h1 := inside_bound c ch h
  have h2 := outside_bound c ch h
  omega

end C11Extremal
