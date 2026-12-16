module

public import OffDiagTrilogy.C11ClassicalDirac
public import OffDiagTrilogy.C11Ear
public import OffDiagTrilogy.C11CertSixteen

@[expose] public section

/-! From a wrong-parity ear on a long even cycle to a long odd cycle.
The two arc lengths sum to the length of the original cycle. This leaves
only the case of a diameter on a sixteen-cycle. -/
open SimpleGraph Finset
namespace C11Extremal
open Kopylov
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

def EarHyp (G : Graph) : Prop :=
  ∀ (S : VS) (_ : TwoOn G S) (_ : ¬ Bip G S) {n : ℕ} {f : Fin n → V}
    (_ : Cyc G S f) (_ : 16 ≤ n) (_ : n % 2 = 0),
    ∃ (i j : Fin n) (P : List V), i.val < j.val ∧ IsSimplePath G P ∧
      (∀ v ∈ P, v ∈ S) ∧ ∃ h : 2 ≤ P.length,
        P[0]'(by omega) = f i ∧ P[P.length-1]'(by omega) = f j ∧
        (∀ t : ℕ, 0 < t → ∀ ht : t+1 < P.length, P[t]'(by omega) ∉ verts f) ∧
        (P.length - 1 + j.val - i.val) % 2 = 1

def DiameterHyp (G : Graph) [DecidableRel G.Adj] : Prop :=
  ∀ S : VS, S.card ≤ 24 → (∀ x ∈ S, 8 ≤ deg G S x) →
    ∀ f : Fin 16 → V, Cyc G S f → G.Adj (f 0) (f 8) → LongOdd G S

variable {G : Graph} [DecidableRel G.Adj] {S : VS} {n : ℕ} {f : Fin n → V}

/-- Transfer the list-cycle statement on the induced graph to ambient vertices. -/
theorem dirac_on (hc : TwoOn G S) {δ : ℕ} (lo : 8 ≤ δ) (sz : 2 * δ ≤ S.card)
    (hd : ∀ x ∈ S, δ ≤ deg G S x) : ∃ n, 2 * δ ≤ n ∧ HasC G S n := by
  let H : SimpleGraph S := G.comap Subtype.val
  have d' (x : S) : δ ≤ deg H univ x := by
    change δ ≤ (univ.filter fun y : S => G.Adj x.val y.val).card
    rw [← deg_image G _ Subtype.val_injective,image_val]
    exact hd _ x.prop
  obtain ⟨C,c,le⟩ := dirac_bound H lo (by simpa) hc d'
  exact ⟨C.length,le,Subtype.val ∘ C.get,
    Subtype.val_injective.comp (List.nodup_iff_injective_get.mp c.2.1),
    fun i => (C.get i).prop,c.2.2⟩

/-- The two endpoints are ordered as requested, whether the chosen arc
runs clockwise or anticlockwise. -/
private theorem cycle_arc_fwd (c : Cyc G S f) (i j : Fin n) (k : ℕ)
    (hk : k < n) (endpt : (i.val + k) % n = j.val) :
    ∃ L, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ verts f) ∧ ∃ h : L.length = k + 1,
      L[0]'(by omega) = f i ∧ L[L.length-1]'(by omega) = f j := by
  let t : Fin (k+1) → Fin n := fun a => ⟨(i.val + a.val) % n, Nat.mod_lt _ (by omega)⟩
  have ti : Function.Injective t := by
    intro a b he
    have e := congrArg Fin.val he
    dsimp [t] at e
    have aux (z : Fin (k+1)) : (i.val + z.val) % n =
        if i.val + z.val < n then i.val + z.val else i.val + z.val - n := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [aux, aux] at e
    split_ifs at e <;> exact Fin.ext (by omega)
  refine ⟨List.ofFn (f ∘ t),⟨List.nodup_ofFn.mpr (c.inj.comp ti),?_⟩,?_,
    List.length_ofFn,?_,?_⟩
  · rw [isChain_iff_get]
    intro a ha
    rw [List.length_ofFn] at ha
    have he : t ⟨a+1,ha⟩ = step (t ⟨a,by omega⟩) := by
      apply Fin.ext
      dsimp [t,step]
      rw [← Nat.add_assoc,Nat.mod_add_mod]
    simp only [List.getElem_ofFn,Function.comp_apply,he]
    exact c.adj _
  · intro x hx
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
    exact vm f _
  · simp only [List.getElem_ofFn,Function.comp_apply]
    exact congrArg f (Fin.ext (by simp [t,Nat.mod_eq_of_lt i.isLt]))
  · simp only [List.getElem_ofFn,Function.comp_apply,List.length_ofFn,Nat.add_sub_cancel]
    exact congrArg f (Fin.ext endpt)

private theorem cycle_arc (c : Cyc G S f) (i j : Fin n) (k : ℕ)
    (hk : k < n) (endpt : (i.val + k) % n = j.val ∨ (j.val + k) % n = i.val) :
    ∃ L, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ verts f) ∧ ∃ h : L.length = k + 1,
      L[0]'(by omega) = f i ∧ L[L.length-1]'(by omega) = f j := by
  rcases endpt with h|h
  · exact cycle_arc_fwd c i j k hk h
  obtain ⟨L,p,m,l,a,b⟩ := cycle_arc_fwd c j i k hk h
  refine ⟨L.reverse,isSimplePath_reverse p,fun x hx => m x (List.mem_reverse.mp hx),
    by simpa,?_,?_⟩
  · simpa [List.getElem_reverse] using b
  · rw [List.getElem_reverse]
    convert a using 2
    simp [List.length_reverse]

theorem odd_from_arc (c : Cyc G S f) (i j : Fin n) (k : ℕ)
    (hp : 0 < k) (hk : k < n)
    (endpt : (i.val + k) % n = j.val ∨ (j.val + k) % n = i.val)
    (P : List V) (path : IsSimplePath G P) (mem : ∀ v ∈ P, v ∈ S) (len : 2 ≤ P.length)
    (fst : P[0]'(by omega) = f i) (lst : P[P.length-1]'(by omega) = f j)
    (inside : ∀ t : ℕ, 0 < t → ∀ ht : t+1 < P.length, P[t]'(by omega) ∉ verts f)
    (hl : 11 ≤ P.length - 1 + k) (ho : (P.length - 1 + k) % 2 = 1) :
    LongOdd G S := by
  obtain ⟨L,p,m,l,a,b⟩ := cycle_arc c i j k hk endpt
  let C := L ++ (P.reverse.tail.take (P.length - 2))
  have cyc : IsSimpleCycle G C := isSimpleCycle_of_two_paths p path
    (by omega) len (by omega) (a.trans fst.symm) (b.trans lst.symm)
    (fun x hx t ht ht' eq => inside t ht ht' (eq.symm ▸ m _ hx))
  have cl : C.length = P.length - 1 + k := by
    simp only [C,List.length_append,List.length_take,List.length_tail,List.length_reverse]; omega
  have cm (v : V) (hv : v ∈ C) : v ∈ S := by
    rcases List.mem_append.mp hv with h|h
    · exact c.sub (m _ h)
    exact mem _ (List.mem_reverse.mp (List.mem_of_mem_tail (List.mem_of_mem_take h)))
  exact ⟨C.length,by omega,⟨C.length / 2,by omega⟩,C.get,
    List.nodup_iff_injective_get.mp cyc.2.1, fun i => cm _ (List.get_mem _ _),cyc.2.2⟩

theorem voss11_of_ear (G : Graph) [DecidableRel G.Adj] (ear : EarHyp G)
    (diam : DiameterHyp G) : Voss11 G := by
  intro A _ _ hc nb δ lo sz small hd
  obtain ⟨n,ge,f,c⟩ := dirac_on hc lo (by omega) hd
  by_cases odd : n % 2 = 1
  · exact ⟨n,by omega,⟨n/2,by omega⟩,f,c⟩
  obtain ⟨i,j,P,lt,p,pm,pl,a,b,out,bad⟩ := ear A hc nb c (by omega) (by omega)
  by_cases h : 11 ≤ P.length - 1 + (j.val - i.val)
  · apply odd_from_arc c i j (j.val - i.val) (by omega) (by omega) (.inl ?_)
      P p pm pl a b out h (by omega)
    rw [Nat.add_sub_of_le lt.le,Nat.mod_eq_of_lt j.isLt]
  by_cases h' : 11 ≤ P.length - 1 + (n - (j.val - i.val))
  · apply odd_from_arc c i j (n - (j.val - i.val)) (by omega) (by omega) (.inr ?_)
      P p pm pl a b out h' (by omega)
    rw [show j.val + (n - (j.val - i.val)) = n + i.val by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt i.isLt]
  have e : n = 16 := by omega
  subst n
  have endpts : G.Adj (f i) (f j) := by
    have ad := (isChain_iff_get _).mp p.2 0 (by omega)
    have e : P[0+1]'(by omega) = P[P.length-1]'(by omega) := by congr 1; omega
    rw [a,e,b] at ad
    exact ad
  let g : Fin 16 → V := fun t => f (i+t)
  have r : Cyc G A g := by
    refine ⟨fun _ _ he => add_left_cancel (c.inj he), fun _ => c.mem _,fun t => ?_⟩
    change G.Adj _ (f (i+(t+1)))
    rw [← add_assoc]
    exact c.adj _
  apply diam A (small (by omega)) (fun x hx => lo.trans (hd x hx)) g r
  have add : i + 8 = j := by
    apply Fin.ext
    change (i.val + 8) % 16 = j.val
    omega
  simpa [g,add] using endpts

theorem voss11 (G : Graph) [DecidableRel G.Adj] : Voss11 G :=
  voss11_of_ear G (wrong_ear G) (sixteen_odd G)

end C11Extremal
