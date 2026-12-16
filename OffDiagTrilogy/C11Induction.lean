module

public import OffDiagTrilogy.C11Bipartite
public import OffDiagTrilogy.C11Classical
public import OffDiagTrilogy.C11Tables

@[expose] public section

/-! The unrestricted remainder bound and the hereditary seed-free induction. -/
open SimpleGraph Finset
namespace C11Extremal
set_option maxHeartbeats 1600000

variable {G : Graph} [DecidableRel G.Adj] {S : VS}

theorem z32_le_M (a b : ℕ) (ha : a ≤ 15) (hb : b ≤ 15) :
    z32 a b ≤ M (a + b) := by
  have check : ∀ i j : Fin 16, z32 i.val j.val ≤ M (i.val + j.val) := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨b,by omega⟩

theorem Bip.sparse_bound (bp : Bip G S) (ha : AlphaOn G S) (hs : SeedFree G S) :
    edges G S ≤ M S.card := by
  obtain ⟨A,B,hd,rfl,ia,ib⟩ := bp
  have ca := ha A subset_union_left ia
  have cb := ha B subset_union_right ib
  rw [split_edges G hd,no_edges G ia,no_edges G ib,zero_add,zero_add,card_union_of_disjoint hd]
  exact (crossEdges_le_z32 hs subset_union_left subset_union_right hd ia ib ca cb).trans
    (z32_le_M _ _ ca cb)

theorem unrestricted_of_classical (br : Brandt11 G) (ko : Kopylov11 G)
    (hn : ¬ HasC G S 11) (hi : S.card ≤ 24) : edges G S ≤ F0 S.card := by
  refine block_induction (fun A => ¬ HasC G A 11) F0 24
    (fun h t => noCycle_sub h t) F0_small F0_cut ?_ hn hi
  intro A lo hi no hc _
  obtain ⟨b,k₂,k₅,bip⟩ := F0_base _ lo hi
  by_cases bp : Bip G A
  · have := bp.bound
    omega
  exact nonbipartite_of_classical br ko lo hi hc bp no b k₂ k₅

theorem peel_min_degree (lo : 21 ≤ S.card) (hi : S.card ≤ 41)
    (ih : ∀ T ⊆ S, T.card < S.card → edges G T ≤ M T.card)
    (he : M S.card < edges G S) : ∀ v ∈ S, d S.card ≤ deg G S v := by
  intro v hv
  have eq := card_erase_of_mem hv
  have prev := ih _ (erase_subset v S) (by omega)
  rw [eq] at prev
  have := M_peel _ lo hi
  have := erase_edges G hv
  omega

theorem sparse_of_classical_late (br : Brandt11 G) (ko : Kopylov11 G)
    (vo : Voss11 G) (late : Late G) (hn : ¬ HasC G S 11)
    (ha : AlphaOn G S) (hs : SeedFree G S) : edges G S ≤ M S.card := by
  have hi : S.card ≤ 41 := by simpa [V] using card_le_univ S
  refine block_induction (fun A => ¬ HasC G A 11 ∧ AlphaOn G A ∧ SeedFree G A) M 41
    (fun h t => ⟨noCycle_sub h.1 t, h.2.1.sub t, h.2.2.sub t⟩)
    M_small M_cut ?_ ⟨hn,ha,hs⟩ hi
  rintro A lo hi ⟨no,alpha,free⟩ hc ih
  by_cases bp : Bip G A
  · exact bp.sparse_bound alpha free
  by_cases small : A.card ≤ 20
  · obtain ⟨b,k₂,k₅⟩ := M_base _ lo small
    exact nonbipartite_of_classical br ko lo (by omega) hc bp no b k₂ k₅
  have big : 21 ≤ A.card := by omega
  by_contra! he
  have hd := peel_min_degree big hi ih he
  obtain ⟨dl,_⟩ := d_range _ big hi
  have order : 2*d A.card + 1 ≤ A.card := by unfold d; split_ifs <;> omega
  have h8 : d A.card = 8 → A.card ≤ 24 := by unfold d; split_ifs <;> omega
  have odd := vo A big hi hc bp _ dl order h8 hd
  exact he.not_ge (late A big hi no odd hd ih)

end C11Extremal
