import Bits.KernelTime

/-!
Independent executable checks of the standalone program. These calculations
are not imported by the proofs. Run with Lean after building Bits.KernelTime.
-/
namespace Bits.KernelTests

abbrev Pt := ℕ × ℕ
def enc (l : List Pt) := D.a (l.map fun (a,b) => D.a [D.n a,D.n b])

def execute (w m n b : ℕ) (R L : D) : D :=
  KernelCost.program.run w (.p (.p (.n m) (.p (.n n) (.n b))) (.p R L))

def parse (m : ℕ) : D → Option Pt
  | .a [.n x, .n y] => if x < m && y < m then some (x,y) else none
  | _ => none

/-- Enumerate one generator at a time, independently of Euclid. -/
def span (m : ℕ) (L : List Pt) : List Pt :=
  L.foldl (fun H p =>
    if p ∈ H then H else
      ((List.range m).flatMap fun k => H.map fun a =>
        ((a.1 + k*p.1) % m,(a.2 + k*p.2) % m)).eraseDups) [(0,0)]

def check (w m b : ℕ) (R L : List Pt) (all : List Pt) : IO Unit := do
  let .a data := execute w m 2 b (enc R) (enc L)
    | throw (IO.userError "Expected an array")
  let some S := data.mapM (parse m)
    | throw (IO.userError "Malformed output vector")
  let got := span m S
  let want := all.filter fun v => R.all fun r => (v.1*r.1 + v.2*r.2) % m == 0
  unless S.length == R.length + L.length && got.length == want.length &&
      got.all (fun v => v ∈ want) do
    throw <| IO.userError s!"Kernel mismatch for modulus {m}, rows {R}, input {L}, output {S}"

def grid (m : ℕ) := (List.range m).flatMap fun a => (List.range m).map fun b => (a,b)

def run : IO Unit := do
  let units := [(1,0),(0,1)]
  let mut systems := 0
  let mut candidates := 0
  for m in [2,3,4,5,6,7] do
    let all := grid m
    for r in all do
      for s in all do
        check 8 m 3 [r,s] units all
        systems := systems + 1
        candidates := candidates + all.length
  for m in [8,9,10,12,15] do
    let all := grid m
    for r in all do
      check 10 m 4 [r] units all
      systems := systems + 1
      candidates := candidates + all.length
  IO.println s!"Passed {systems} dense systems covering {candidates} candidate vectors"
  let mut extra := 0
  for m in [4,6] do
    for L in [[],[(0,0)],[(2,0),(0,2)],[(1,1),(1,1)],[(1,2),(2,1)]] do
      let initial := span m L
      for r in grid m do
        check 8 m 3 (List.replicate (8-L.length) r) L initial
        extra := extra + 1
  IO.println s!"Passed {extra} systems reaching the list length limit"
  let .a [.a [.n 0], .a [.n 3]] :=
    execute 8 6 1 3 (.a [.a [.n 2]]) (.a [.a [.n 1]])
    | throw (IO.userError "Missing period generator")
  let .a [.a [],.a [],.a []] := execute 8 2 0 2 (.a [.a [],.a [],.a []]) (.a [])
    | throw (IO.userError "Wrong output at dimension zero")
  IO.println "Passed period-generator and dimension-zero checks"

#eval run
end Bits.KernelTests

namespace Bits.KernelTests
open KernelCost (System report valuesAt)

def torsion : System where
  w := 8
  m := 6
  b := 3
  n := 1
  R := [fun _ => 2]
  L := [fun _ => 1]
  hw := by decide
  hm := by decide
  hmb := by decide
  hb := by decide
  hn := by decide
  hlen := by decide

def unsorted : System where
  w := 10
  m := 12
  b := 4
  n := 2
  R := [fun i => if i.val = 0 then 4 else 6]
  L := [fun i => if i.val = 0 then 1 else 0,fun i => if i.val = 0 then 0 else 1]
  hw := by decide
  hm := by decide
  hmb := by decide
  hb := by decide
  hn := by decide
  hlen := by decide

def replay (s : System) (expected : List (List ℕ)) : IO Unit := do
  let r := report s
  let raw := r.events.foldl RAM.Event.apply (RAM.start s.w).raw
  let charge := r.bill KernelCost.program s.w (KernelCost.encode s.b s.R s.L)
  unless r.root < raw.next && raw.next == r.memory.next &&
      2 + (r.events.map RAM.Event.cells).sum == raw.next &&
      valuesAt r.memory r.root == expected && valuesAt raw r.root == expected &&
      charge ≤ 128 * 1300000^2 * 500000 * (s.w + 1)^24 do
    throw <| IO.userError s!"Trace check failed at modulus {s.m}"
  IO.println s!"Replayed {r.events.length} events, modulus {s.m}, output {expected}"

#eval replay torsion [[0],[3]]
#eval replay unsorted [[3,10],[3,10],[6,6]]

end Bits.KernelTests
