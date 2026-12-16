module

public import OffDiagTrilogy.C11SparseBranchB

@[expose] public section

/-! Transfer the hereditary estimate to any finite vertex type by embedding
it into Fin 41. All assumptions are applied only to the image subset. -/
open SimpleGraph Finset
namespace C11Extremal
set_option maxHeartbeats 1000000

theorem sparse_all_orders {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (ht : Fintype.card W ≤ 41)
    (hno : ¬ (cycleGraph 11 ⊑ G)) (halpha : ∀ I : Finset W, Ind G I → I.card ≤ 15)
    (hs : ∀ A B : Finset W, ¬ DenseSeed G A B) :
    G.edgeFinset.card ≤ M (Fintype.card W) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card V by simpa [V] using ht)
  let H := G.map e
  let S := univ.image e
  have adj (x y : W) : H.Adj (e x) (e y) ↔ G.Adj x y := map_adj_apply
  have repr (T : VS) (h : T ⊆ S) : ∃ I : Finset W, I.image e = T := by
    refine ⟨univ.filter (fun w => e w ∈ T),?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hw).2
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (h hv)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hv⟩,rfl⟩
  have independent (I : Finset W) (h : Ind H (I.image e)) : Ind G I :=
    fun x hx y hy a => h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) ((adj x y).mpr a)
  have count (A B : Finset W) :
      crossEdges H (A.image e) (B.image e) = crossEdges G A B := by
    rw [crossEdges_eq_sum_deg,crossEdges_eq_sum_deg,sum_image e.injective.injOn]
    refine sum_congr rfl fun a _ => ?_
    rw [filter_image,card_image_of_injective _ e.injective]
    congr 1
    ext b
    simp only [mem_filter,adj]
  have no : ¬ HasC H S 11 := by
    rintro ⟨f,c⟩
    choose g _ hg using fun i => mem_image.mp (c.mem i)
    refine hno (copyEleven g ?_ ?_)
    · intro a b h
      exact c.inj (by rw [← hg,← hg,h])
    · intro i
      rw [← adj,hg,hg]
      exact c.adj i
  have alpha : AlphaOn H S := by
    intro T h
    obtain ⟨I,rfl⟩ := repr T h
    rw [card_image_of_injective _ e.injective]
    exact fun hi => halpha I (independent I hi)
  have free : SeedFree H S := by
    intro T h U k seed
    obtain ⟨A,rfl⟩ := repr T h
    obtain ⟨B,rfl⟩ := repr U k
    obtain ⟨dis,ca,cb,ia,ib,dense⟩ := seed
    rw [card_image_of_injective _ e.injective] at ca cb
    have ab : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp dis (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    apply hs A B
    refine ⟨ab,ca,cb,independent _ ia,independent _ ib,?_⟩
    change 32 ≤ crossEdges G A B
    rw [← count]
    exact dense
  have bound := sparse_hereditary no alpha free
  have num : S.card = Fintype.card W := (card_image_of_injective _ e.injective).trans card_univ
  have cnt : orderedEdgesIn H S = orderedEdgesIn G univ := count _ _
  rw [← double H,← two_mul_edgeFinset_card] at cnt
  rw [num] at bound
  omega

end C11Extremal
