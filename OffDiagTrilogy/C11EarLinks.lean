module

public import OffDiagTrilogy.C11Classical

@[expose] public section

/-! A path between two already coloured vertices must have prescribed parity.
To extend a colouring by one vertex, we need a path avoiding its predecessor. -/
open SimpleGraph Finset
namespace C11Extremal.Ear
set_option maxHeartbeats 1400000

variable {G : Graph} {S T : VS} {a b x y z : V} {L R : List V}

def Link (G : Graph) (x : V) (L : List V) (y : V) :=
  (x :: (L ++ [y])).IsChain G.Adj

lemma link_split : Link G a (L ++ x :: R) b ↔ Link G a L x ∧ Link G x R b := by
  unfold Link
  rw [List.append_assoc,List.cons_append,List.isChain_cons_split]

lemma link_rev (h : Link G a L b) : Link G b L.reverse a := by
  have k := List.isChain_reverse.mpr (h.imp (fun _ _ h => h.symm) :
    (a :: (L ++ [b])).IsChain (fun x y => G.Adj y x))
  simpa [Link] using k

lemma link_cons : Link G a (x :: L) b ↔ G.Adj a x ∧ Link G x L b := by
  simp only [Link,List.cons_append,List.isChain_cons_cons]

/-- Trim a path at the last exit from A and the first visit to B. -/
lemma trim {a b : V} {L : List V} (A B : V → Prop) (ha : A a) (hb : B b) (chain : Link G a L b)
    (nd : L.Nodup) (inside : ∀ u ∈ L, u ∈ S) :
    ∃ u v D, A u ∧ B v ∧ Link G u D v ∧ D.Nodup ∧
      ∀ w ∈ D, w ∈ S ∧ ¬ A w ∧ ¬ B w := by
  by_cases h : ∀ w ∈ L, ¬ A w ∧ ¬ B w
  · exact ⟨a,b,L,ha,hb,chain,nd,fun w hw => ⟨inside w hw,h w hw⟩⟩
  push Not at h
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hw
  obtain ⟨left,right⟩ := link_split.mp chain
  obtain ⟨nl,nr,_⟩ := List.nodup_append.mp nd
  by_cases aw : A w
  · exact trim A B aw hb right nr.of_cons (fun z hz => inside z (by simp [hz]))
  · exact trim A B ha (hw' aw) left nl (fun z hz => inside z (by simp [hz]))
termination_by L.length
decreasing_by all_goals decreasing_tactic

lemma connecting (P : V → Prop) (ne : a ≠ b)
    (path : ∃ L : List S, IsSimplePath (G.comap Subtype.val) L ∧ (∀ x ∈ L, P x.val) ∧
      ∃ h : L ≠ [], (L.head h).val = a ∧ (L.getLast h).val = b) :
    ∃ L, Link G a L b ∧ L.Nodup ∧ ∀ v ∈ L, v ∈ S ∧ P v := by
  obtain ⟨M,⟨nd,ch⟩,hp,h,ha,hb⟩ := path
  cases M with
  | nil => contradiction
  | cons x xs =>
    have hn : xs ≠ [] := by
      rintro rfl
      exact ne (ha.symm.trans hb)
    obtain ⟨ys,y,e⟩ : ∃ (ys : List S) (y : S), xs = ys ++ [y] :=
      ⟨xs.dropLast,xs.getLast hn,(List.dropLast_append_getLast hn).symm⟩
    subst xs
    have hy : y.val = b := by simpa using hb
    change x.val = a at ha
    subst a b
    refine ⟨ys.map Subtype.val,?_,?_,?_⟩
    · have m : ((x :: (ys ++ [y])).map Subtype.val).IsChain G.Adj :=
        by rw [List.isChain_iff_getElem]; simp only [List.length_map,List.getElem_map]; exact List.isChain_iff_getElem.mp ch
      simpa [Link] using m
    · exact (List.nodup_append.mp nd.of_cons).1.map Subtype.val_injective
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      exact ⟨z.prop,hp _ (by simp [hz])⟩

theorem frontier (hc : TwoOn G S) (ts : T ⊆ S) (tn : T.Nonempty) (ne : T ≠ S) :
    ∃ a ∈ T, ∃ b ∈ S \ T, G.Adj a b := by
  obtain ⟨a,ha⟩ := tn
  obtain ⟨b,hb,bt⟩ := Set.not_subset.mp
    (show ¬ (S : Set V) ⊆ (T : Set V) from fun h => ne (Subset.antisymm ts h))
  obtain ⟨L,ch,nd,m⟩ := connecting (G := G) (S := S) (fun _ => True)
    (show a ≠ b by rintro rfl; exact bt ha) (by
      obtain ⟨M,p,h,u,v⟩ := hc.1 ⟨a,ts ha⟩ ⟨b,hb⟩
      exact ⟨M,p,by simp,h,congrArg Subtype.val u,congrArg Subtype.val v⟩)
  obtain ⟨u,v,D,hu,hv,e,_,d⟩ := trim (· ∈ T) (· ∈ S \ T) ha
    (mem_sdiff.mpr ⟨hb,bt⟩) ch nd (fun x h => (m x h).1)
  cases D with
  | nil => exact ⟨u,hu,v,hv,List.isChain_pair.mp e⟩
  | cons x xs =>
    obtain ⟨a,b⟩ := link_cons.mp e
    have wx := d x (by simp)
    exact ⟨u,hu,x,mem_sdiff.mpr ⟨wx.1,wx.2.1⟩,a⟩

/-- A connector leaving the cycle based at a, with other end in T.
The internal vertices avoid both the cycle and T. -/
lemma escape (hc : TwoOn G S) (ts : T ⊆ S) (ht : 2 ≤ T.card) (ha : a ∈ T)
    (hn : L ≠ []) (outside : ∀ u ∈ L, u ∈ S \ T) :
    ∃ w ∈ L, ∃ v ∈ T, a ≠ v ∧ ∃ D, Link G w D v ∧ D.Nodup ∧
      ∀ z ∈ D, z ∈ S \ T ∧ z ∉ L := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L hn
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨ya,yt⟩ := mem_erase.mp hy
  obtain ⟨xs,xt⟩ := mem_sdiff.mp (outside x hx)
  have xa : x ≠ a := by rintro rfl; exact xt ha
  have xy : x ≠ y := by rintro rfl; exact xt yt
  obtain ⟨M,ch,nd,m⟩ := connecting (G := G) (S := S) (· ≠ a) xy (by
    obtain ⟨M,p,n,h,u,v⟩ := hc.2 ⟨a,ts ha⟩ ⟨x,xs⟩ ⟨y,ts yt⟩
      (fun e => xa (congrArg Subtype.val e)) (fun e => ya (congrArg Subtype.val e))
    exact ⟨M,p,fun z hz e => n ((show z = ⟨a,ts ha⟩ from Subtype.ext e) ▸ hz),
      h,congrArg Subtype.val u,congrArg Subtype.val v⟩)
  obtain ⟨w,v,D,hw,hv,e,d,h⟩ := trim (S := S.erase a) (· ∈ L) (· ∈ T.erase a)
    hx hy ch nd (fun z hz => mem_erase.mpr ⟨(m z hz).2,(m z hz).1⟩)
  refine ⟨w,hw,v,(mem_erase.mp hv).2,(mem_erase.mp hv).1.symm,D,e,d,?_⟩
  intro z hz
  obtain ⟨zs,nl,nt⟩ := h z hz
  exact ⟨mem_sdiff.mpr ⟨(mem_erase.mp zs).2,fun h => nt (mem_erase.mpr
    ⟨(mem_erase.mp zs).1,h⟩)⟩,nl⟩

end C11Extremal.Ear
