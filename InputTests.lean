import Bits.CheckInput

/-!
Run the actual syntax on the complete binary tree through depth fifteen.
The reference predicate uses the only three possible layouts at these
lengths. No computational result is used in any theorem.
-/

namespace InputTests
open Bits Bits.Wire

def check (l : List Bool) (expected : Bool) : IO Unit := do
  let d := CheckInput.program.run (Wire.width l.length) (Wire.input l)
  let result ← match d with
  | .n 0 => pure false
  | .n 1 => pure true
  | _ => throw (IO.userError "the checker did not return a bit")
  unless result == expected do
    throw (IO.userError s!"bad answer on {l}, expected {expected}")

def smallExpected : List Bool → Bool
  | [true, false, true, _, _, _, _, false] => true
  | [true, false, true, _, _, _, _, false, _, _, _, _, false] => true
  | [true, true, false, a, b, _, _, _, _, _, _, _, _, x, y] =>
    decide (2*x.toNat + y.toNat < 2*a.toNat + b.toNat)
  | _ => false

def allShort : IO Unit := do
  let mut count := 0
  let mut accepted := 0
  for k in [:16] do
    for v in [:2^k] do
      let l := List.ofFn fun e : Fin k => v.testBit e.val
      let expected := smallExpected l
      check l expected
      count := count + 1
      accepted := accepted + expected.toNat
  unless count == 65535 && accepted == 1808 do
    throw (IO.userError s!"unexpected totals {count} and {accepted}")
  IO.println s!"{count} strings of length at most 15, {accepted} valid, all correct"

def longer : IO Unit := do
  let s := frame 8 [6, 0, 1, 255, 7, 0, 1, 0, 0, 0, 5, 0, 2, 1, 3, 4]
  check s true
  check (s.dropLast) false
  check (s ++ [false]) false
  check (frame 8 [6, 0, 1, 255, 7, 0, 1, 0, 0, 0, 6, 0, 2, 1, 3, 4]) false
  check (frame 8 [0, 0, 1, 255, 7, 0]) false
  check (frame 31 [2^31-1, 0, 1, 7, 2^31-1, 2^31-2]) true
  check (List.replicate 63 true) false
  IO.println "7 longer cases correct"

#eval longer
#eval allShort

end InputTests
