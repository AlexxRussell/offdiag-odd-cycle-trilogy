module

public import OffDiagTrilogy.C11BrandtFullCheck

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Brandt
open Cert
set_option maxHeartbeats 500000
namespace Full

variable {G : Graph} {S : VS} {f : Fin 12 → V} {x : V}

theorem no_short (no : ¬ HasC G S 11) :
    ∀ k, 11 ≤ k → k < 12 → k % 2 = 1 → ¬ HasC G S k := by
  intro k lo hi _
  rwa [show k = 11 by omega]

theorem check_edges (c : Cyc G S f) (no : ¬ HasC G S 11) (hx : x ∈ S \ verts f)
    {t : List ℕ} (ht : ∀ i : Fin 12, i.val ∈ t ↔ G.Adj x (f i))
    {i j : Fin 12} (ha : G.Adj (f i) (f j)) {w : ℕ}
    (hc : checkCycle 12 13 (test t (key 12 i j)) (decode w) = true) : False := by
  let F : ℕ → V := fun a => if h : a < 12 then f ⟨a,h⟩ else x
  have nx (k : Fin 12) : x ≠ f k := by
    intro he
    exact (mem_sdiff.mp hx).2 (he.symm ▸ vm _ _)
  refine checkCycle_sound F ?_ ?_ ?_ (no_short no) hc
  · intro a ha b hb he
    unfold F at he
    split at he <;> split at he
    · exact congrArg (Fin.val : Fin 12 → ℕ) (c.inj he)
    · exact (nx _ he.symm).elim
    · exact (nx _ he).elim
    · omega
  · intro a _
    unfold F
    split
    · exact c.mem _
    · exact (mem_sdiff.mp hx).1
  · intro a _ b _ he
    by_cases ia : a < 12
    · by_cases ib : b < 12
      · simp only [test,if_pos ia,if_pos ib,Bool.or_eq_true,beq_iff_eq] at he
        simp only [F,dif_pos ia,dif_pos ib]
        rcases he with hr | hk
        · rcases (rim_eq (a := ⟨a,ia⟩) (b := ⟨b,ib⟩)).mp hr with h | h
          · rw [← h]; exact c.adj _
          · rw [← h]; exact (c.adj _).symm
        · rcases key_eq (i := ⟨a,ia⟩) (j := ⟨b,ib⟩) (a := i) (b := j) hk with
            ⟨h1,h2⟩ | ⟨h1,h2⟩
          · rw [h1,h2]; exact ha
          · rw [h1,h2]; exact ha.symm
      · simp [test,ia,ib] at he
        simpa only [F,dif_pos ia,dif_neg ib] using ((ht ⟨a,ia⟩).mp he).symm
    · simp [test,ia] at he
      simpa only [F,dif_neg ia,dif_pos he.1] using (ht ⟨b,he.1⟩).mp he.2

end Full
open Full

theorem full_mask {G : Graph} [DecidableRel G.Adj] {S : VS} {f : Fin 12 → V}
    (c : Cyc G S f) (no : ¬ HasC G S 11) (big : 28 ≤ edges G (verts f))
    {x : V} (hx : x ∈ S \ verts f) (hd : deg G (verts f) x = 6) :
    (∀ i j : Fin 12, i.val%2 = j.val%2 → ¬ G.Adj (f i) (f j)) ∧
      (∃ b : ℕ, b < 2 ∧ ∀ i : Fin 12, G.Adj x (f i) ↔ i.val % 2 = b) := by
  obtain ⟨t,nd,hm,ok⟩ := explore_mask c hx (no_short no) rowCover
  have hl := mask_card c x
  rw [← hm,List.toFinset_card_of_nodup nd,hd] at hl
  have ht (i : Fin 12) : i.val ∈ t ↔ G.Adj x (f i) := by
    rw [← List.mem_toFinset,hm,mem_mask]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.isLt,h⟩⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨u,b⟩,hr,he⟩ := ok.resolve_left (by omega)
  change u = t at he
  subst u
  have hb : accepted t b = true := List.all_eq_true.mp allAccepted (t,b) hr
  rw [accepted, Bool.and_eq_true, Bool.or_eq_true] at hb
  have allowPair (i j : Fin 12) (h : G.Adj (f i) (f j)) : (i,j) ∈ permitted b := by
    have ne : i ≠ j := fun he => h.ne (congrArg f he)
    have inactive : (bits b).testBit (key 12 i j) = false := by
      apply Bool.eq_false_iff.mpr
      intro blocked
      obtain ⟨w,hw⟩ := bits_sound blocked
      have hcycle := List.all_eq_true.mp hb.1 (key 12 i j,w) hw
      exact check_edges c no hx ht (i := i) (j := j) h (w := w) hcycle
    simp [permitted, ne, inactive]
  rcases hb.2 with small | large
  · have sub : ordered G f ⊆ (permitted b).toFinset := fun ij hij =>
      List.mem_toFinset.mpr (allowPair ij.1 ij.2 (mem_filter.mp hij).2)
    have bound := ((card_le_card sub).trans (List.toFinset_card_le _)).trans (of_decide_eq_true small)
    have eq := double G (verts f)
    rw [verts,image_edges G f c.inj] at eq
    change 2 * edges G (verts f) = (ordered G f).card at eq
    omega
  · rw [Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at large
    obtain ⟨z,hz,hm⟩ := large.2
    refine ⟨?_,z,List.mem_range.mp hz,?_⟩
    · intro i j eq ha
      have h' := large.1 _ (allowPair i j ha)
      simp [eq] at h'
    · intro i
      rw [← ht i]
      have eq := List.all_eq_true.mp hm i.val (List.mem_range.mpr i.isLt)
      exact ⟨fun h => beq_iff_eq.mp ((beq_iff_eq.mp eq).symm.trans (List.contains_iff_mem.mpr h)),
        fun h => List.contains_iff_mem.mp ((beq_iff_eq.mp eq).trans (beq_iff_eq.mpr h))⟩

end C11Extremal.Brandt
