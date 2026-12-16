module

public import OffDiagTrilogy.C11EarLinks

@[expose] public section

/-! Extending the parity colouring one vertex at a time. The invariant tests
simple paths whose interior lies outside the coloured set. -/
open SimpleGraph Finset
namespace C11Extremal
namespace Ear
set_option maxHeartbeats 1400000
variable {G : Graph} {S T : VS} {a b x y z : V} {L R : List V} {p : V → ℕ}

def Good (G : Graph) (S T : VS) (p : V → ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ L : List V, L.Nodup →
    (∀ u ∈ L, u ∈ S \ T) → Link G a L b → (p a + p b + L.length) % 2 = 1

/-- If both ends are a, use a connector avoiding a. Following either arc up
to its first vertex gives two paths with the same prescribed parity. -/
lemma return_odd (hc : TwoOn G S) (ts : T ⊆ S) (ht : 2 ≤ T.card) (good : Good G S T p)
    (ha : a ∈ T) (nd : L.Nodup) (outside : ∀ u ∈ L, u ∈ S \ T) (h : Link G a L a)
    (ne : L ≠ []) : L.length % 2 = 1 := by
  obtain ⟨w,hw,v,hv,av,D,conn,d,ds⟩ := escape hc ts ht ha ne outside
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hw
  have aux (M : List V) (mn : M.Nodup) (sub : ∀ z ∈ M, z ∈ l ++ w :: r)
      (wm : w ∉ M) (path : Link G a M w) :
      (p a + p v + M.length + 1 + D.length) % 2 = 1 := by
    have g := good a ha v hv av (M ++ w :: D)
    have key : (M ++ w :: D).Nodup := by
      refine List.nodup_append.mpr ⟨mn,List.nodup_cons.mpr
        ⟨fun hw' => (ds w hw').2 hw,d⟩,?_⟩
      intro u hu z hz e
      subst z
      rcases List.mem_cons.mp hz with rfl|h'
      · contradiction
      · exact (ds _ h').2 (sub u hu)
    have mem (u) (hu : u ∈ M ++ w :: D) : u ∈ S \ T := by
      rcases List.mem_append.mp hu with hu|hu
      · exact outside _ (sub _ hu)
      rcases List.mem_cons.mp hu with rfl|h'
      · exact outside _ hw
      · exact (ds _ h').1
    have := g key mem (link_split.mpr ⟨path,conn⟩)
    simp only [List.length_append,List.length_cons] at this
    omega
  obtain ⟨ln,rn,dis⟩ := List.nodup_append.mp nd
  obtain ⟨left,right⟩ := link_split.mp h
  have p1 := aux l ln (fun _ hz => List.mem_append_left _ hz)
    (fun hm => dis _ hm _ (List.mem_cons_self ..) rfl) left
  have p2 := aux r.reverse (List.nodup_reverse.mpr rn.of_cons) (fun z hz => by simpa using
    (List.mem_append_right l (List.mem_cons_of_mem w (List.mem_reverse.mp hz))))
    (by simpa using (List.nodup_cons.mp rn).1) (link_rev right)
  rw [List.length_reverse] at p2
  simp only [List.length_append,List.length_cons]
  omega

lemma extend (hc : TwoOn G S) (ts : T ⊆ S) (ht : 2 ≤ T.card) (good : Good G S T p)
    (ha : a ∈ T) (hx : x ∈ S \ T) (adj : G.Adj a x) :
    ∃ p', Good G S (insert x T) p' := by
  let p' := fun v => if v = x then p a + 1 else p v
  have old (v) (hv : v ∈ T) : p' v = p v :=
    if_neg (by rintro rfl; exact (mem_sdiff.mp hx).2 hv)
  have interior (M : List V) (out : ∀ u ∈ M, u ∈ S \ insert x T) :
      ∀ u ∈ M, u ∈ S \ T := by
    intro u hu
    obtain ⟨h,k⟩ := mem_sdiff.mp (out u hu)
    exact mem_sdiff.mpr ⟨h,fun he => k (mem_insert_of_mem he)⟩
  have new (b) (hb : b ∈ T) (M : List V) (nd : M.Nodup)
      (out : ∀ u ∈ M, u ∈ S \ insert x T) (ch : Link G x M b) :
      (p' x + p' b + M.length) % 2 = 1 := by
    have m : (x::M).Nodup := List.nodup_cons.mpr ⟨fun h =>
      (mem_sdiff.mp (out x h)).2 (mem_insert_self _ _),nd⟩
    have k : ∀ u ∈ x::M, u ∈ S \ T := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact hx
      · exact interior _ out _ h
    have q := link_cons.mpr ⟨adj,ch⟩
    rw [old _ hb,show p' x = p a+1 by simp [p']]
    by_cases ab : a = b
    · subst b
      have r := return_odd hc ts ht good ha m k q (by simp)
      rw [List.length_cons] at r
      omega
    have r := good _ ha _ hb ab _ m k q
    rw [List.length_cons] at r
    omega
  refine ⟨p',?_⟩
  intro u hu0 v hv0 ne M nd out ch
  rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hv0 with rfl|hv
  · exact (ne rfl).elim
  · exact new _ hv M nd out ch
  · have q := new _ hu M.reverse (List.nodup_reverse.mpr nd) (fun z hz => out _ (List.mem_reverse.mp hz))
      (link_rev ch)
    rw [List.length_reverse,add_comm (p' _) (p' u)] at q
    exact q
  · rw [old _ hu,old _ hv]
    exact good u hu v hv ne _ nd (interior _ out) ch

theorem bip_of_good (hc : TwoOn G S) (ts : T ⊆ S) (ht : 2 ≤ T.card)
    (good : Good G S T p) : Bip G S := by
  classical
  let fam := univ.filter (fun D : VS => D ⊆ S ∧ 2 ≤ D.card ∧ ∃ c, Good G S D c)
  have tn : T ∈ fam := mem_filter.mpr ⟨mem_univ _,ts,ht,p,good⟩
  obtain ⟨D,m,mx⟩ := exists_max_image fam Finset.card ⟨T,tn⟩
  obtain ⟨ds,sz,c,g⟩ := (mem_filter.mp m).2
  have eq : D = S := by
    by_contra h
    obtain ⟨a,ha,x,hx,ax⟩ := frontier hc ds (card_pos.mp (by omega)) h
    have e := extend hc ds sz g ha hx ax
    have cd := card_insert_of_notMem (mem_sdiff.mp hx).2
    have := mx (insert x D) (mem_filter.mpr ⟨mem_univ _,insert_subset (mem_sdiff.mp hx).1 ds,
      by omega,e⟩)
    omega
  subst D
  let part (r : ℕ) := S.filter (fun v => c v % 2 = r)
  have ind (r) : Ind G (part r) := by
    intro u hu v hv a
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨hv,q⟩ := mem_filter.mp hv
    have h := g u hu v hv a.ne [] (by simp) (by simp) (List.isChain_pair.mpr a)
    simp only [List.length_nil] at h
    omega
  refine ⟨part 0,part 1,disjoint_left.mpr (fun v h k => ?_),?_,ind 0,ind 1⟩
  · exact Nat.zero_ne_one ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  · ext v
    simp only [part,mem_union,mem_filter]
    have : c v % 2 = 0 ∨ c v % 2 = 1 := by omega
    tauto
end Ear

open Ear
set_option maxHeartbeats 1800000

theorem wrong_ear (G : Graph) (S : VS) (hc : TwoOn G S) (nb : ¬ Bip G S)
    {n : ℕ} {f : Fin n → V} (c : Cyc G S f) (lo : 16 ≤ n) (_even : n % 2 = 0) :
    ∃ (i j : Fin n) (P : List V), i.val < j.val ∧ IsSimplePath G P ∧ (∀ v ∈ P, v ∈ S) ∧
      ∃ h : 2 ≤ P.length, P[0]'(by omega) = f i ∧ P[P.length-1]'(by omega) = f j ∧
        (∀ t : ℕ, 0 < t → ∀ ht : t+1 < P.length, P[t]'(by omega) ∉ verts f) ∧
        (P.length-1+j.val-i.val)%2 = 1 := by
  classical
  by_contra bad
  let p : V → ℕ := Function.extend f Fin.val (fun _ => 0)
  have pi (i : Fin n) : p (f i) = i.val := c.inj.extend_apply _ _ i
  have ord (i j : Fin n) (ij : i.val < j.val) (L : List V) (nd : L.Nodup)
      (out : ∀ v ∈ L, v ∈ S \ verts f) (link : Link G (f i) L (f j)) :
      (i.val + j.val + L.length) % 2 = 1 := by
    by_contra he
    let P := f i :: (L ++ [f j])
    have len : P.length = L.length + 2 := by simp [P]
    have miss (k : Fin n) : f k ∉ L := fun h => (mem_sdiff.mp (out _ h)).2 (vm _ _)
    have ne : f i ≠ f j := c.inj.ne (by omega)
    have ndP : P.Nodup := by
      simp [P, List.nodup_append, miss, ne, nd]
      exact fun a h e => miss j (e ▸ h)
    refine bad ⟨i,j,P,ij,⟨ndP,link⟩,?_,by omega,rfl,?_,?_,by omega⟩
    · intro v hv
      simp [P] at hv
      rcases hv with rfl|h|rfl
      · exact c.mem _
      · exact (mem_sdiff.mp (out _ h)).1
      · exact c.mem _
    · have np : P ≠ [] := by simp [P]
      rw [← List.getLast_eq_getElem np]
      simp [P]
    · intro t pos ht
      cases t with
      | zero => omega
      | succ k =>
        have hk : k < L.length := by omega
        simp only [P,List.getElem_cons_succ,List.getElem_append_left hk]
        exact (mem_sdiff.mp (out _ (List.getElem_mem hk))).2
  apply nb
  apply bip_of_good (p := p) hc c.sub (by rw [vc c.inj]; omega)
  intro u hu v hv uv L nd out link
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  rw [pi,pi]
  have ne : i.val ≠ j.val := fun e => uv (congrArg f (Fin.ext e))
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ord i j lt L nd out link
  · have h := ord j i gt L.reverse (List.nodup_reverse.mpr nd) (fun _ h => out _ (List.mem_reverse.mp h))
      (link_rev link)
    rwa [List.length_reverse,add_comm j.val i.val] at h

end C11Extremal
