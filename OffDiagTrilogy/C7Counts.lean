module

public import OffDiagTrilogy.OffDiagDefs

@[expose] public section

namespace OffDiagOdd.C7
open SimpleGraph Finset

abbrev V := Fin 25
abbrev VS := Finset V
abbrev Graph := SimpleGraph V
variable (G : Graph) [DecidableRel G.Adj]

def nb (S : VS) (x : V) := S.filter (G.Adj x)
def deg (S : VS) (x : V) := (nb G S x).card
/-- Ordered incidences. In particular, taking the same set twice counts each edge twice. -/
def cut (S T : VS) := ∑ x ∈ S, deg G T x

lemma mem_nb {S : VS} {x y : V} : y ∈ nb G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma deg_le (S : VS) (x : V) : deg G S x ≤ S.card := card_filter_le _ _

lemma cut_comm (S T : VS) : cut G S T = cut G T S := by
  simp only [cut, deg, nb, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj_comm]

lemma cut_add {S T : VS} (h : Disjoint S T) (U : VS) :
    cut G (S ∪ T) U = cut G S U + cut G T U := sum_union h

lemma cut_add_right {S T : VS} (h : Disjoint S T) (U : VS) :
    cut G U (S ∪ T) = cut G U S + cut G U T := by
  rw [cut_comm, cut_add G h, cut_comm G S, cut_comm G T]

lemma cut_split {S T : VS} (h : Disjoint S T) :
    cut G (S ∪ T) (S ∪ T) = cut G S S + 2 * cut G S T + cut G T T := by
  rw [cut_add G h, cut_add_right G h, cut_add_right G h, cut_comm G T S]
  omega

lemma cut_le {S T : VS} {k : ℕ} (h : ∀ x ∈ S, deg G T x ≤ k) :
    cut G S T ≤ S.card * k := by
  simpa [cut] using (sum_le_sum h : ∑ x ∈ S, deg G T x ≤ ∑ _ ∈ S, k)

lemma cut_all : cut G univ univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  unfold deg
  congr 1
  ext y
  simp [mem_nb]

def Indep (S : VS) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
def Alpha : Prop := ∀ S : VS, Indep G S → S.card ≤ 9
lemma cut_zero {S T : VS} (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    cut G S T = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
  exact filter_eq_empty_iff.mpr (h x hx)

lemma split_vertex (x : V) (A B : VS) (hA : A = nb G univ x)
    (hB : B = (univ.erase x) \ A) :
    A.card + B.card = 24 ∧
    2 * G.edgeFinset.card = 2 * A.card + cut G A A + 2 * cut G B A + cut G B B := by
  have s : A ⊆ univ.erase x := by
    intro y hy
    rw [hA, mem_nb] at hy
    exact mem_erase.mpr ⟨hy.2.ne.symm, mem_univ _⟩
  have u : A ∪ B = univ.erase x := by rw [hB, union_sdiff_of_subset s]
  have dis : Disjoint A B := by rw [hB]; exact disjoint_sdiff
  have c := card_union_of_disjoint dis
  rw [u, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at c
  refine ⟨c.symm, ?_⟩
  have d : Disjoint {x} (A ∪ B) := by simp [u]
  have e := cut_split G d
  have f : ({x} : VS) ∪ (A ∪ B) = univ := by simp [u]
  have t : cut G {x} (A ∪ B) = A.card := by
    rw [u, hA]
    simp only [cut, sum_singleton, deg]
    congr 1
    ext y
    rw [mem_nb, mem_nb, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have z : cut G {x} {x} = 0 := cut_zero G (by simp)
  rw [f, cut_all, z, t, cut_split G dis, cut_comm G A B] at e
  omega

omit [DecidableRel G.Adj] in
lemma cycle7 {a b c d e f g : V} (hn : [a,b,c,d,e,f,g].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (ga : G.Adj g a) : cycleGraph 7 ⊑ G := by
  let p : Fin 7 → V := ![a,b,c,d,e,f,g]
  have hi : Function.Injective p := by
    apply List.nodup_ofFn.mp
    change [a,b,c,d,e,f,g].Nodup
    exact hn
  have step : ∀ i, G.Adj (p i) (p (i+1)) := by
    intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact ga
  refine ⟨⟨⟨p, ?_⟩,hi⟩⟩
  intro i j hij
  rw [cycleGraph_adj] at hij
  rcases hij with h | h
  · rw [sub_eq_iff_eq_add'] at h
    rw [h]
    exact (step j).symm
  · rw [sub_eq_iff_eq_add'] at h
    rw [h]
    exact step i

end OffDiagOdd.C7

namespace OffDiagOdd.C7
open SimpleGraph Finset

variable {G : Graph} [DecidableRel G.Adj] {A B : VS} {v : V}

/-- The two-step paths from the root cannot produce a five-edge path
between two neighbors of the root. -/
lemma no_shared (hn : ¬ cycleGraph 7 ⊑ G)
    (ha : ∀ a ∈ A, G.Adj v a) (hv : v ∉ B) (hd : Disjoint A B)
    {x y z b a : V} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hxz : x ≠ z)
    (hyz : y ≠ z) (hxy : G.Adj x y)
    (hb : b ∈ A) (hxb : G.Adj x b) (hzb : G.Adj z b)
    (haa : a ∈ A) (hya : G.Adj y a) (hne : a ≠ b)
    (hk : 3 ≤ deg G A z) : False := by
  have ex : ¬ nb G A z ⊆ {a,b} := by
    intro h
    have d := card_le_card h
    rw [card_pair hne] at d
    exact (by decide : ¬ 3 ≤ 2) (hk.trans d)
  obtain ⟨c,hc,ho⟩ := not_subset.mp ex
  obtain ⟨hca,hzc⟩ := (mem_nb G).mp hc
  simp only [mem_insert,mem_singleton,not_or] at ho
  have out : ∀ u ∈ A, ∀ w ∈ B, u ≠ w := fun u hu _ hw e =>
    disjoint_left.mp hd hu (e.symm ▸ hw)
  have root : ∀ w ∈ B, v ≠ w := fun _ hw e => hv (e.symm ▸ hw)
  apply hn
  refine cycle7 G ?_ (ha a haa) hya.symm hxy.symm hxb hzb.symm hzc (ha c hca).symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
  exact ⟨⟨(ha a haa).ne, root _ hy, root _ hx, (ha b hb).ne, root _ hz, (ha c hca).ne,
    by simp⟩, ⟨out _ haa _ hy, out _ haa _ hx, hne, out _ haa _ hz, Ne.symm ho.1, by simp⟩,
    ⟨hxy.ne.symm, (out _ hb _ hy).symm, hyz, (out _ hca _ hy).symm, by simp⟩,
    ⟨hxb.ne, hxz, (out _ hca _ hx).symm, by simp⟩,
    ⟨hzb.ne.symm, Ne.symm ho.2, by simp⟩, ⟨hzc.ne, by simp⟩, by simp⟩

lemma saturate (hα : Alpha G) (hi : Indep G A) (hc : A.card = 9)
    (x : V) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
  by_contra! h
  have t := hα (insert x A) (by
    intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · simp
    · exact h _ hb
    · exact fun hab => h _ ha hab.symm
    · exact hi _ ha _ hb)
  rw [card_insert_of_notMem hx, hc] at t
  omega

omit [DecidableRel G.Adj] in
lemma size_limit {C : VS} (hn : ¬ cycleGraph 7 ⊑ G)
    (h : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) : C.card ≤ 6 := by
  by_contra! big
  obtain ⟨S,s,c⟩ := exists_subset_card_eq (show 7 ≤ C.card from big)
  let p : Fin 7 → S := (Fintype.equivFinOfCardEq (by simpa using c)).symm
  have inj : Function.Injective p := Equiv.injective _
  apply hn
  refine ⟨⟨⟨fun i => (p i).val, ?_⟩, Subtype.val_injective.comp inj⟩⟩
  intro i j e
  exact h _ (s (p i).prop) _ (s (p j).prop)
    (fun eq => e.ne (inj (Subtype.ext eq)))

abbrev N (G : Graph) [DecidableRel G.Adj] (v : V) := nb G univ v

/-- A vertex with exactly nine neighbors, all pairwise nonadjacent. -/
structure Star (G : Graph) [DecidableRel G.Adj] (v : V) : Prop where
  size : (N G v).card = 9
  ind : Indep G (N G v)

@[simp] lemma inN {x y : V} : y ∈ N G x ↔ G.Adj x y := by simp [N, mem_nb]

end OffDiagOdd.C7
