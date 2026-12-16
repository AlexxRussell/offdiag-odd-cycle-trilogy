module

public import Mathlib

@[expose] public section

/-!
# Finite families of alternating paths in a six-by-six rectangle

For each length through seven we give five edge-disjoint paths. For the
longest two lengths we use two families. The first bounds the number of
paths lost to each endpoint or interior hole. The other avoids row and
column five, for use after moving two interior holes to those lines.
-/

namespace C11Extremal.SeedPaths

abbrev Idx := Fin 6
abbrev Vertex := Idx ⊕ Idx
abbrev Edge := Idx × Idx
abbrev L : Idx → Vertex := Sum.inl
abbrev R : Idx → Vertex := Sum.inr
abbrev Seq (k : ℕ) := Fin (k + 1) → Vertex

def link : Vertex → Vertex → Option Edge
  | .inl p, .inr q => some (p,q)
  | .inr q, .inl p => some (p,q)
  | _, _ => none

def step {k : ℕ} (p : Seq k) (i : Fin k) := link (p i.castSucc) (p i.succ)

abbrev Valid {k : ℕ} (t : Vertex) (p : Seq k) : Prop :=
  p 0 = L 0 ∧ p (Fin.last k) = t ∧
  (∀ i j, p i = p j → i = j) ∧ (∀ i, (step p i).isSome = true)

def uses {k : ℕ} (p : Seq k) (e : Edge) : Bool := decide (∃ i, step p i = some e)

def Family (k : ℕ) (t : Vertex) (w : Edge → ℕ) (n : ℕ) : Prop :=
  ∃ ps : List (Seq k), ps.length = n ∧ (ps.all (fun p => decide (Valid t p)) = true) ∧
    ∀ e, ps.countP (fun p => uses p e) ≤ w e

abbrev Internal (t : Vertex) (e : Edge) : Prop :=
  e.1 ≠ 0 ∧ L e.1 ≠ t ∧ R e.2 ≠ t

def full (t : Vertex) (b : ℕ) (e : Edge) : ℕ := b + if Internal t e then 1 else 0
def reduced (m : ℕ) (e : Edge) : ℕ := if e.1 = 5 ∨ e.2 = 5 then 0 else m

private def paths2 : List (Seq 2) :=
  [ ![L 0, R 0, L 1],
    ![L 0, R 1, L 1],
    ![L 0, R 2, L 1],
    ![L 0, R 3, L 1],
    ![L 0, R 4, L 1] ]

set_option maxHeartbeats 2000000 in
theorem family2 : Family 2 (L 1) (fun _ => 1) 5 :=
  ⟨paths2, rfl, by decide, by decide⟩

private def paths3 : List (Seq 3) :=
  [ ![L 0, R 1, L 1, R 0],
    ![L 0, R 2, L 2, R 0],
    ![L 0, R 3, L 3, R 0],
    ![L 0, R 4, L 4, R 0],
    ![L 0, R 5, L 5, R 0] ]

set_option maxHeartbeats 2000000 in
theorem family3 : Family 3 (R 0) (fun _ => 1) 5 :=
  ⟨paths3, rfl, by decide, by decide⟩

private def paths4 : List (Seq 4) :=
  [ ![L 0, R 0, L 2, R 1, L 1],
    ![L 0, R 2, L 2, R 3, L 1],
    ![L 0, R 4, L 2, R 5, L 1],
    ![L 0, R 1, L 3, R 0, L 1],
    ![L 0, R 3, L 3, R 2, L 1] ]

set_option maxHeartbeats 2000000 in
theorem family4 : Family 4 (L 1) (fun _ => 1) 5 :=
  ⟨paths4, rfl, by decide, by decide⟩

private def paths5 : List (Seq 5) :=
  [ ![L 0, R 1, L 1, R 2, L 2, R 0],
    ![L 0, R 3, L 1, R 4, L 3, R 0],
    ![L 0, R 4, L 2, R 5, L 1, R 0],
    ![L 0, R 2, L 3, R 1, L 4, R 0],
    ![L 0, R 5, L 3, R 3, L 5, R 0] ]

set_option maxHeartbeats 2000000 in
theorem family5 : Family 5 (R 0) (fun _ => 1) 5 :=
  ⟨paths5, rfl, by decide, by decide⟩

private def paths6 : List (Seq 6) :=
  [ ![L 0, R 0, L 2, R 1, L 3, R 2, L 1],
    ![L 0, R 2, L 2, R 3, L 3, R 0, L 1],
    ![L 0, R 4, L 2, R 5, L 4, R 1, L 1],
    ![L 0, R 5, L 3, R 4, L 5, R 3, L 1],
    ![L 0, R 3, L 4, R 0, L 5, R 5, L 1] ]

set_option maxHeartbeats 2000000 in
theorem family6 : Family 6 (L 1) (fun _ => 1) 5 :=
  ⟨paths6, rfl, by decide, by decide⟩

private def paths7 : List (Seq 7) :=
  [ ![L 0, R 1, L 1, R 2, L 2, R 3, L 3, R 0],
    ![L 0, R 3, L 1, R 4, L 2, R 1, L 4, R 0],
    ![L 0, R 5, L 3, R 2, L 4, R 3, L 5, R 0],
    ![L 0, R 4, L 3, R 1, L 5, R 5, L 1, R 0],
    ![L 0, R 2, L 5, R 4, L 4, R 5, L 2, R 0] ]

set_option maxHeartbeats 2000000 in
theorem family7 : Family 7 (R 0) (fun _ => 1) 5 :=
  ⟨paths7, rfl, by decide, by decide⟩

private def paths8 : List (Seq 8) :=
  [ ![L 0, R 0, L 2, R 1, L 3, R 2, L 4, R 3, L 1],
    ![L 0, R 1, L 2, R 2, L 3, R 3, L 4, R 4, L 1],
    ![L 0, R 2, L 2, R 3, L 3, R 4, L 4, R 5, L 1],
    ![L 0, R 3, L 2, R 4, L 3, R 5, L 4, R 0, L 1],
    ![L 0, R 4, L 2, R 5, L 3, R 0, L 4, R 1, L 1],
    ![L 0, R 5, L 2, R 0, L 3, R 1, L 4, R 2, L 1] ]

set_option maxHeartbeats 2000000 in
theorem family8 : Family 8 (L 1) (full (L 1) 1) 6 :=
  ⟨paths8, rfl, by decide, by decide⟩

private def paths8Red : List (Seq 8) :=
  [ ![L 0, R 0, L 2, R 1, L 3, R 2, L 4, R 3, L 1],
    ![L 0, R 1, L 2, R 2, L 3, R 3, L 4, R 4, L 1],
    ![L 0, R 2, L 2, R 3, L 3, R 4, L 4, R 0, L 1],
    ![L 0, R 3, L 2, R 4, L 3, R 0, L 4, R 1, L 1],
    ![L 0, R 4, L 2, R 0, L 3, R 1, L 4, R 2, L 1] ]

set_option maxHeartbeats 2000000 in
theorem family8Red : Family 8 (L 1) (reduced 2) 5 :=
  ⟨paths8Red, rfl, by decide, by decide⟩

private def paths9 : List (Seq 9) :=
  [ ![L 0, R 1, L 1, R 3, L 2, R 4, L 3, R 2, L 4, R 0],
    ![L 0, R 1, L 3, R 3, L 4, R 4, L 5, R 2, L 1, R 0],
    ![L 0, R 2, L 2, R 4, L 3, R 5, L 4, R 3, L 5, R 0],
    ![L 0, R 2, L 4, R 4, L 5, R 5, L 1, R 3, L 2, R 0],
    ![L 0, R 3, L 3, R 5, L 4, R 1, L 5, R 4, L 1, R 0],
    ![L 0, R 3, L 5, R 5, L 1, R 1, L 2, R 4, L 3, R 0],
    ![L 0, R 4, L 4, R 1, L 5, R 2, L 1, R 5, L 2, R 0],
    ![L 0, R 4, L 1, R 1, L 2, R 2, L 3, R 5, L 4, R 0],
    ![L 0, R 5, L 5, R 2, L 1, R 3, L 2, R 1, L 3, R 0],
    ![L 0, R 5, L 2, R 2, L 3, R 3, L 4, R 1, L 5, R 0] ]

set_option maxHeartbeats 2000000 in
theorem family9 : Family 9 (R 0) (full (R 0) 2) 10 :=
  ⟨paths9, rfl, by decide, by decide⟩

private def paths9Red : List (Seq 9) :=
  [ ![L 0, R 1, L 1, R 2, L 2, R 3, L 3, R 4, L 4, R 0],
    ![L 0, R 2, L 1, R 3, L 2, R 4, L 3, R 1, L 4, R 0],
    ![L 0, R 3, L 1, R 4, L 2, R 1, L 3, R 2, L 4, R 0],
    ![L 0, R 4, L 1, R 1, L 2, R 2, L 3, R 3, L 4, R 0],
    ![L 0, R 1, L 2, R 2, L 3, R 3, L 4, R 4, L 1, R 0],
    ![L 0, R 2, L 2, R 3, L 3, R 4, L 4, R 1, L 1, R 0],
    ![L 0, R 3, L 2, R 4, L 3, R 1, L 4, R 2, L 1, R 0],
    ![L 0, R 4, L 2, R 1, L 3, R 2, L 4, R 3, L 1, R 0],
    ![L 0, R 1, L 3, R 2, L 4, R 3, L 1, R 4, L 2, R 0],
    ![L 0, R 2, L 3, R 3, L 4, R 4, L 1, R 1, L 2, R 0],
    ![L 0, R 3, L 3, R 4, L 4, R 1, L 1, R 2, L 2, R 0],
    ![L 0, R 4, L 3, R 1, L 4, R 2, L 1, R 3, L 2, R 0],
    ![L 0, R 1, L 4, R 2, L 1, R 3, L 2, R 4, L 3, R 0],
    ![L 0, R 2, L 4, R 3, L 1, R 4, L 2, R 1, L 3, R 0],
    ![L 0, R 3, L 4, R 4, L 1, R 1, L 2, R 2, L 3, R 0],
    ![L 0, R 4, L 4, R 1, L 1, R 2, L 2, R 3, L 3, R 0] ]

set_option maxHeartbeats 2000000 in
theorem family9Red : Family 9 (R 0) (reduced 7) 16 :=
  ⟨paths9Red, rfl, by decide, by decide⟩

end C11Extremal.SeedPaths
