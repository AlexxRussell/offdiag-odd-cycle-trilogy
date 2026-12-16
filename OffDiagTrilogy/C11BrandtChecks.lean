module

public import OffDiagTrilogy.C11CertMasks

@[expose] public section

open Finset
namespace C11Extremal.Brandt
open Cert

def compatible (i j : ℕ) : Bool :=
  let d := (j%12 + 12 - i%12)%12
  if i/12 = j/12 then !(d == 3 || d == 9)
  else !(d == 4 || d == 5 || d == 7 || d == 8)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 8000 in
theorem triangleCheck :
    explore compatible (fun T => T.length ≤ 9) [] (List.range 36) = true := by decide +kernel

end C11Extremal.Brandt
