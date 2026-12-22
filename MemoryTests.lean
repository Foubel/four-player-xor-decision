import Bits
namespace Bits.Trial
theorem smallInput (n : ℕ) : Small 8 (.n (n%256)) := by
  rw [Small]
  change n % 256 < 256
  exact Nat.mod_lt n (by decide)
def work (p : P) (n : ℕ) : IO Unit := do
  let x := D.n (n%256)
  let r := runRAM p 8 (by decide) x (smallInput n)
  let bs := Storage.image 8 r
  let out := Storage.readAt (Storage.slot 8) bs r.root
  let again := r.events.foldl RAM.Event.apply (RAM.start 8).raw
  unless out.value == r.num && r.num == (p.run 8 x).num &&
      again.next == r.memory.next && (again.read r.root).value == r.num &&
      bs.length == r.memory.next * (16 * 8) do
    throw <| IO.userError "inconsistent trace or storage"
def smoke : IO Unit := do
  let ps : List P := [.var, .zero, .one, .calc .add .var .one .zero,
    .left (.pair .one .var), .right (.pair .one .var), .len (.tab .var .var),
    .idx (.single .var) .zero, .len (.map (.single .one) .var),
    .fold (.single .one) .zero (.right (.right .var)),
    .iter .var .one (.right .var), .len (.cat (.single .one) (.single .zero)),
    .len (.flat (.single (.single .var))), .comp (.share .one (.right .var)) (.choose .var .zero .one)]
  for p in ps do
    for n in [0,7,255] do work p n
  IO.println "42 physical heap checks and receipt replays passed."
  if BinaryIO.answer [] then throw <| IO.userError "empty input accepted"
  IO.println "Full physical decision on empty input returned false."
#eval smoke
end Bits.Trial
