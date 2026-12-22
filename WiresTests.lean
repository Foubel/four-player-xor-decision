import Bits.FiniteWires
namespace Bits.FiniteWires
def check : IO Unit := do
  let mut total := 0
  for w in [0,1,2,3,4,8] do
    let m := 2 ^ w
    let vals := if w ≤ 4 then List.range m else [0,1,2,3,127,128,254,255]
    let blob := library w
    unless blob.length ≤ (RAM.library w)^2 do
      throw <| IO.userError s!"Library overflow at width {w}"
    for op in operations do
      let c := fetch w op blob
      for x in vals do
        for y in vals do
          for z in vals do
            let bits := bitsIn w x y z
            let result := compute c bits
            unless result.length == w && unpack result == op.eval x y z % m do
              throw <| IO.userError s!"Mismatch at {w} {repr op} {x} {y} {z}"
            total := total+1
    IO.println s!"width {w}, {blob.length} bits, {total} checks so far"
#eval check
end Bits.FiniteWires
