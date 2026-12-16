module

public import OffDiagTrilogy.C11CertTree
public import OffDiagTrilogy.C11CertMasks

@[expose] public section

/-! The unordered edge ab has key min(a,b) * n + max(a,b).
The key set of the non-rim edges covers all chords, counting each edge once. -/

open SimpleGraph Finset
namespace C11Extremal.Cert
set_option maxHeartbeats 1000000

theorem key_comm (n a b : ℕ) : key n a b = key n b a := by
  simp [key, min_comm, max_comm]

private theorem key_left {n a b c d : ℕ} (hb : b < n) (hd : d < n)
    (h : a*n+b = c*n+d) : a = c := by
  rcases lt_trichotomy a c with l | e | g
  · have h' := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul] at h'
    omega
  · exact e
  · have h' := Nat.mul_le_mul_right n g
    rw [Nat.succ_mul] at h'
    omega

variable {G : Graph} {n : ℕ} {S : VS} {f : Fin n → V}

theorem key_eq {i j a b : Fin n} (h : key n i j = key n a b) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  unfold key at h
  have he := key_left (by omega) (by omega) h
  rw [he] at h
  have hm := Nat.add_left_cancel h
  omega

theorem rim_comm (n a b : ℕ) : rim n a b = rim n b a := by
  simp [rim, Bool.or_comm]

theorem rim_eq {a b : Fin n} :
    rim n a b = true ↔ step a = b ∨ step b = a := by
  simp [rim, step, Fin.ext_iff]

def ordered (G : Graph) [DecidableRel G.Adj] {n : ℕ} (f : Fin n → V) :=
  (univ ×ˢ univ).filter (fun p : Fin n × Fin n => G.Adj (f p.1) (f p.2))

def chords (G : Graph) [DecidableRel G.Adj] {n : ℕ} (f : Fin n → V) : Finset ℕ :=
  ((ordered G f).filter (fun p => rim n p.1 p.2 = false)).image
    (fun p => key n p.1 p.2)

variable [DecidableRel G.Adj]

theorem key_mem {i j : Fin n} :
    key n i j ∈ chords G f ↔ G.Adj (f i) (f j) ∧ rim n i j = false := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨hg,hr⟩ := mem_filter.mp hp
    have ha : G.Adj (f a) (f b) := (mem_filter.mp hg).2
    rcases key_eq (i := a) (j := b) (a := i) (b := j) he with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha,hr⟩
    · exact ⟨ha.symm, (rim_comm _ _ _).trans hr⟩
  · rintro ⟨ha,hr⟩
    exact mem_image.mpr ⟨(i,j), mem_filter.mpr
      ⟨mem_filter.mpr ⟨by simp,ha⟩,hr⟩, rfl⟩

theorem chord_count (c : Cyc G S f) : edges G (verts f) ≤ n + (chords G f).card := by
  let R := univ.image (fun i : Fin n => key n i (step i))
  have hr : R.card ≤ n := by
    simpa using card_image_le (s := univ) (f := fun i : Fin n => key n i (step i))
  have hkey (p : Fin n × Fin n) (hp : p ∈ ordered G f) :
      key n p.1 p.2 ∈ R ∪ chords G f := by
    by_cases he : rim n p.1 p.2 = true
    · apply mem_union_left
      rcases rim_eq.mp he with ha | hb
      · exact mem_image.mpr ⟨p.1,mem_univ _,by rw [ha]⟩
      · exact mem_image.mpr ⟨p.2,mem_univ _,by rw [hb,key_comm]⟩
    · exact mem_union_right _ (key_mem.mpr ⟨(mem_filter.mp hp).2,by simpa using he⟩)
  have ho : (ordered G f).card ≤ ((R ∪ chords G f) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn
      (fun p : Fin n × Fin n => (key n p.1 p.2,decide (p.1 < p.2))) ?_ ?_
    · intro p hp
      exact mem_product.mpr ⟨hkey p hp,mem_univ _⟩
    · intro a _ b _ he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      have h3 := key_eq (i := a.1) (j := a.2) (a := b.1) (b := b.2) h1
      have h4 : a.1 < a.2 ↔ b.1 < b.2 := by simpa using h2
      exact Prod.ext (by omega) (by omega)
  rw [card_product, card_univ, Fintype.card_bool] at ho
  have hd := double G (verts f)
  rw [verts, image_edges G f c.inj] at hd
  change 2 * edges G (verts f) = (ordered G f).card at hd
  have hu := card_union_le R (chords G f)
  omega

theorem chords_safe (c : Cyc G S f)
    (no : ∀ k, 11 ≤ k → k < n → k % 2 = 1 → ¬ HasC G S k) :
    Safe n (chords G f) := by
  let F : ℕ → V := fun i => if h : i < n then f ⟨i,h⟩ else 0
  intro t ht L hl
  refine checkCycle_sound F ?_ ?_ ?_ no hl
  · intro i hi j hj he
    simp only [F, dif_pos hi, dif_pos hj] at he
    exact congrArg (Fin.val : Fin n → ℕ) (c.inj he)
  · intro i hi
    simpa [F,hi] using c.mem ⟨i,hi⟩
  · intro i hi j hj he
    simp only [F,dif_pos hi,dif_pos hj]
    simp only [adjTest, Bool.or_eq_true, List.contains_iff_mem] at he
    rcases he with h | h
    · rcases (rim_eq (a := ⟨i,hi⟩) (b := ⟨j,hj⟩)).mp h with ha | hb
      · rw [← ha]; exact c.adj _
      · rw [← hb]; exact (c.adj _).symm
    · exact ((key_mem (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)).mp (ht _ h)).1

end C11Extremal.Cert
