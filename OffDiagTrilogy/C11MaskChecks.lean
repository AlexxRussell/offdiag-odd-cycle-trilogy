module

public import OffDiagTrilogy.C11Blockers

@[expose] public section

open SimpleGraph Finset
namespace C11Extremal.Local
open Cert
set_option maxHeartbeats 3000000

structure Row where
  A : Lab
  deny : List Block
  partners : List Lab

structure Test where
  A : Lab
  far : Lab
  other : List Block
  chord : List Block

def turns (n : ℕ) := (List.range n).flatMap fun z => [(z,false),(z,true)]

def turn (n : ℕ) (p : ℕ × Bool) (i : ℕ) : ℕ :=
  (if p.2 then p.1+n-i else p.1+i) % n

def fits (n : ℕ) (T A : Lab) (p : ℕ × Bool) : Bool :=
  A.all (fun i => i < n) &&
  (List.range n).all fun i => A.contains i == T.contains (turn n p i)

def hit (n : ℕ) (T A : Lab) : Bool :=
  T.length == A.length && (turns n).any (fits n T A)

def straight (T : Lab) := hit 13 T [0,1,2,3]

def bigCover (n : ℕ) (rows : List Row) : Bool :=
  explore (allow n) (fun T => T.length < 5 || rows.any (fun r => hit n T r.A)) [] (List.range n)

def bigCheck (n : ℕ) (r : Row) : Bool :=
  pairsOK n 1 r.A r.deny &&
  explore (fun i j => !(blocked r.deny i j)) (fun T => T.length ≤ 2) [] (List.range n)

def smallCover (rows : List Row) : Bool :=
  explore (allow 13) (fun T => T.length != 4 ||
    rows.any (fun r => (r.partners.length ≤ 5 || straight T) && hit 13 T r.A)) [] (List.range 13)

def same (A B : Lab) : Bool := A.all B.contains && B.all A.contains

def smallCheck (tests : List Test) (r : Row) : Bool :=
  pairsOK 13 1 r.A r.deny &&
  explore (fun i j => !(blocked r.deny i j)) (fun T =>
    T.length != 4 || r.partners.contains T) [] (List.range 13) &&
  (r.partners.filter straight).length ≤ 5 &&
  (!(r.partners.any (same r.A)) || tests.any (fun t => t.A == r.A))

def places (t : Test) : Finset (Fin 13) :=
  univ.filter (fun i => i.val ∈ t.far)

def charge (t : Test) : ℕ :=
  ∑ i ∈ places t, (univ.filter (fun j : Fin 13 =>
    i ≠ j ∧ blocked t.chord i.val j.val = false)).card

def testCheck (t : Test) : Bool :=
  pairsOK 13 3 t.A t.other && chordsOK 13 t.A t.chord &&
  decide ((places t).card = 2 ∧ charge t ≤ 6 ∨ (places t).card = 5 ∧ charge t ≤ 16) &&
  (t.A.all (fun i => !(t.far.contains i)) && t.A.length ≤ 4) &&
  explore (fun i j => !(blocked t.other i j)) (fun T =>
    T.length + (T.filter t.far.contains).length ≤ 4) [] (List.range 13)

def largeValid (n : ℕ) (R : List Row) := bigCover n R && R.all (bigCheck n)
def fourValid (R : List Row) (tests : List Test) :=
  smallCover R && R.all (smallCheck tests) && tests.all testCheck
end C11Extremal.Local
