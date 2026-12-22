import Bits.Probes
namespace Bits.Probes
open FiniteWires
def check : IO Unit := do
  let mut total := 0
  for w in [0,1,2,3,4,8] do
    let B := 3*w + 5*(w+1)^2 + addrBits w + 2
    let m := 2 ^ w
    let vals := if w ≤ 2 then List.range m else [0,m-1]
    for op in operations do
      let net := scalar op w
      for x in vals do
        for y in vals do
          for z in vals do
            let t := bitsIn w x y z
            let reply := serial (addrBits w) t net
            unless reply.1 == compute net t && unpack reply.1 == op.eval x y z % m &&
              reply.2 ≤ RAM.price B * (2+net.gates.length) do
              throw <| IO.userError s!"Serial failure at {w} {repr op} {x} {y} {z}"
            total := total+1
    IO.println s!"width {w}, {total} wire scan checks so far"
#eval check
end Bits.Probes
