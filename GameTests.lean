import Bits.Decision
namespace Bits.WireTrial
open Wire

def check (label : String) (s : List Bool) (want : ℕ) : IO Unit := do
  let .n out := Wire.run s | throw (IO.userError s!"{label} is not a number")
  unless out == want do throw (IO.userError s!"{label}: expected {want}, got {out}")
  IO.println s!"{label}, {s.length} bits, output {out}"

#eval check "empty" [] 0
#eval check "single" (frame 1 [1,0,0,0,0,0]) 1
#eval check "conflicting" (frame 2 [2,0,0,0,0,0,0,0,0,0,1]) 0
#eval check "duplicates" (frame 2 [2,0,0,0,0,1,0,0,0,0,1]) 1
#eval check "distinct" (frame 2 [2,0,0,0,0,0,0,0,0,1,1]) 1
#eval check "CHSH padded" (frame 2 [2,3,3,3,3,0,3,1,3,3,0,1,3,3,3,0,1,1,3,3,1]) 0
#eval check "GHZ padded" (frame 2 [2,3,3,3,3,0,3,1,1,3,1,1,3,1,3,1,1,1,3,3,1]) 1
#eval check "modulus zero" (frame 1 [0,0,0,0,0,0]) 0
#eval check "equal boundary" (frame 3 [6,0,0,0,0,6]) 0
#eval check "truncated" ((frame 3 [6,0,0,0,0,5]).dropLast) 0
#eval check "composite torsion" (frame 3 [6,0,0,0,0,5,0,0,0,0,2]) 0
#eval check "two disjoint components" (frame 3 [6,7,7,7,7,5,0,0,0,0,4]) 1
#eval check "wide labels" (frame 11 [3,2047,2047,2047,2047,2]) 1
#eval check "large binary composite" (frame 16 [65535,0,1,2,3,65534]) 1
end Bits.WireTrial
