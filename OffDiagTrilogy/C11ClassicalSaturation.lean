module

public import OffDiagTrilogy.C11ClassicalBridge

@[expose] public section

/-! Maximal graphs of circumference at most ten. -/
open SimpleGraph Finset
namespace C11Extremal.Kopylov
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {W : Type} {H : SimpleGraph W} {x y : W} {P : List W}

def Short (H : SimpleGraph W) : Prop := ∀ n, 11 ≤ n → ∀ f : Fin n → W,
    Function.Injective f → (∀ i, H.Adj (f i) (f (step i))) → False

def Path (H : SimpleGraph W) (P : List W) (x y : W) : Prop :=
  IsSimplePath H P ∧ ∃ h : 11 ≤ P.length, P[0]'(by omega) = x ∧ P[P.length - 1]'(by omega) = y

lemma Path.rev (p : Path H P x y) : Path H P.reverse y x := by
  obtain ⟨hp,hl,hx,hy⟩ := p
  refine ⟨isSimplePath_reverse hp, by rw [List.length_reverse]; omega, ?_, ?_⟩
  · simpa [List.getElem_reverse] using hy
  · rw [List.getElem_reverse]
    convert hx using 2
    simp [List.length_reverse]

lemma Path.prepend (p : Path H P x y) {z : W} (h : H.Adj z x) (hz : z ∉ P) :
    Path H (z :: P) z y := by
  obtain ⟨⟨nd,ch⟩,hl,hx,hy⟩ := p
  refine ⟨⟨List.nodup_cons.mpr ⟨hz,nd⟩,?_⟩,by simp; omega,rfl,?_⟩
  · cases P with
    | nil => simp at hl
    | cons a t =>
      change a = x at hx
      exact List.isChain_cons_cons.mpr ⟨hx.symm ▸ h,ch⟩
  · simp only [List.length_cons,Nat.add_sub_cancel]
    have h1 : (z :: P)[P.length] = (z :: P)[P.length - 1 + 1]'(by simp; omega) := by congr 1; omega
    rw [h1,List.getElem_cons_succ]; exact hy

lemma Path.nonadj (p : Path H P x y) (hs : Short H) : ¬ H.Adj x y := by
  obtain ⟨hp,hl,rfl,rfl⟩ := p
  intro adj
  apply hs P.length hl P.get (List.nodup_iff_injective_get.mp hp.1)
  intro i
  by_cases hi : i.val + 1 < P.length
  · have he : step i = ⟨i.val+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [he]
    exact (isChain_iff_get P).mp hp.2 _ hi
  have he : step i = ⟨0,by omega⟩ := Fin.ext (by simp [step,show i.val + 1 = P.length by omega])
  have hi' : P.get i = P[P.length-1]'(by omega) := congrArg P.get (Fin.ext (show i.val = P.length - 1 by omega))
  rw [he, hi']
  exact adj.symm

private lemma step_shift {n : ℕ} [NeZero n] (hn : 11 ≤ n) (i : Fin n) : step i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % n = (i.val + (1 : Fin n).val) % n
  rw [show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show (1:ℕ) < n by omega)]

/-- Open the cycle at its unique new edge to get a path in the old graph. -/
lemma path_of_extension (hs : Short H) (h : ¬ Short (H ⊔ edge x y)) :
    ∃ P, Path H P x y := by
  unfold Short at h
  push Not at h
  obtain ⟨n,hn,f,fi,fa,_⟩ := h
  have : NeZero n := ⟨by omega⟩
  have bad : ∃ i, ¬ H.Adj (f i) (f (step i)) := by
    by_contra! ha
    exact hs _ hn f fi ha
  obtain ⟨i,hi⟩ := bad
  let g : Fin n → W := fun j => f (step i + j)
  have gi : Function.Injective g := fun _ _ he => add_left_cancel (fi he)
  let z : Fin n := ⟨n-1,by omega⟩
  have end_eq : step i + z = i := by
    rw [step_shift hn, add_assoc, show (1 : Fin n) + z = 0 by
      apply Fin.ext
      change ((1 : Fin n).val + (n-1)) % n = 0
      rw [show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show (1:ℕ) < n by omega),
        show 1 + (n-1) = n by omega, Nat.mod_self], add_zero]
  have ae : (edge x y).Adj (g z) (g 0) := by
    dsimp [g]
    rw [end_eq, add_zero]
    exact (fa i).resolve_left hi
  have pa : Path H (List.ofFn g) (g 0) (g z) := by
    refine ⟨⟨List.nodup_ofFn.mpr gi,?_⟩,by simpa,?_,?_⟩
    · rw [isChain_iff_get]
      intro j hj
      rw [List.length_ofFn] at hj
      let u : Fin n := ⟨j,by omega⟩
      let v : Fin n := ⟨j+1,hj⟩
      have e : step (step i + u) = step i + v := by
        rw [step_shift hn,add_assoc,← step_shift hn]
        exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hj))
      have a := fa (step i + u)
      rw [e] at a
      simp only [List.getElem_ofFn]
      change H.Adj (g u) (g v)
      apply Or.resolve_right a
      change ¬ (edge x y).Adj (g u) (g v)
      have p : g u ≠ g z := gi.ne (by simp [u,z]; omega)
      have q : g u ≠ g 0 ∨ g v ≠ g z := by
        by_cases h : j = 0
        · exact .inr (gi.ne (by simp [v,z]; omega))
        · exact .inl (gi.ne (by intro eq; have := congrArg Fin.val eq; simp [u,h] at this))
      rw [edge_adj] at ae ⊢
      intro hbad
      have rev : g u = g z ∨ g u = g 0 ∧ g v = g z := by
        rcases ae.1 with ⟨e₁,e₂⟩|⟨e₁,e₂⟩ <;>
          rcases hbad.1 with ⟨e₃,e₄⟩|⟨e₃,e₄⟩ <;> simp only [e₁,e₂,e₃,e₄] <;> tauto
      obtain ⟨r,s⟩ := rev.resolve_left p
      exact q.elim (fun h => h r) (fun h => h s)
    · simp only [List.getElem_ofFn]
      exact congrArg g (Fin.ext rfl)
    · simp only [List.getElem_ofFn, List.length_ofFn]
      exact congrArg g (Fin.ext rfl)
  rcases (edge_adj _ _ _ _).mp ae with ⟨⟨e,b⟩|⟨e,b⟩,_⟩
  · exact ⟨_, e ▸ b ▸ pa.rev⟩
  · exact ⟨_, e ▸ b ▸ pa⟩

def Saturated (H : SimpleGraph W) : Prop :=
  Short H ∧ ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ P, Path H P x y

lemma saturate [Fintype W] [DecidableEq W] (hs : Short H) :
    ∃ K : SimpleGraph W, H ≤ K ∧ Saturated K := by
  classical
  obtain ⟨K,hk,sk,mx⟩ := (Set.toFinite {K : SimpleGraph W | Short K}).exists_le_maximal
    (show H ∈ {K : SimpleGraph W | Short K} from hs)
  refine ⟨K,hk,sk,fun x y ne na => path_of_extension sk ?_⟩
  intro sh
  have h : K ⊔ edge x y ≤ K := mx sh le_sup_left
  exact na (h (.inr (by simp [edge_adj,ne])))

lemma two_mono {K : SimpleGraph W} (h : H ≤ K) (hc : IsTwoConnected H) :
    IsTwoConnected K := by
  have up (P : List W) (hp : IsSimplePath H P) : IsSimplePath K P :=
    ⟨hp.1,(isChain_iff_get _).mpr fun i hi => h ((isChain_iff_get P).mp hp.2 i hi)⟩
  constructor
  · intro x y
    obtain ⟨P,p,e⟩ := hc.1 x y
    exact ⟨P,up _ p,e⟩
  · intro z x y xz yz
    obtain ⟨P,p,e⟩ := hc.2 z x y xz yz
    exact ⟨P,up _ p,e⟩

end C11Extremal.Kopylov
