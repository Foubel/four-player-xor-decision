import Bits.Reduction

/-!
Comparison of the two modular tests with an eager solver. The negative
control at m=3, r=2 deliberately violates divisibility. No computation
below is imported by the proof.
-/
namespace ReductionTests
open Bits.Reduction

variable {m n r : ℕ} {d : Fin 4 → ℕ}
def unpack (u : Vector (ZMod m) n) : Vec m n := fun i => u[i.val]
def scale (z : ℤ) (x : Vec m n) : Vec m n := fun i => (z : ZMod m) * x i

def eager (m : ℕ) : Solver m :=
  fun {_} R L => Xor4.Modular.solve Vector.ofFn unpack scale R L

theorem eager_correct [NeZero m] : Correct (eager m) := by
  intro n R L x
  have hu : ∀ v : Vec m n, unpack (Vector.ofFn v) = v := by
    intro v; funext i; simp [unpack]
  have hs : ∀ z (v : Vec m n), scale z v = z • v := by
    intro z v; funext i; simp [scale,zsmul_eq_mul]
  change x ∈ Xor4.Eliminate.lattice (Xor4.Modular.solve Vector.ofFn unpack scale R L) ↔ _
  rw [Xor4.Modular.solve_eq _ _ _ hu hs, Xor4.ModRows.rows_spec]

def check (label : String) (m : ℕ) (q : Table d n) (t : Fin n → ZMod r)
    (expect expectRef : Bool) : IO Unit := do
  let v := run (eager m) q t
  let u := Xor4.Modular.runTable m (Xor4.Algorithm.letterColumns q) t
  if (!(v == expect && u == expectRef)) then
    throw <| IO.userError s!"{label} failed, got {v}, {u}, expected {expect}, {expectRef}"
  IO.println s!"{label} OK  m={m}, r={r}, n={n}, result={v}, reference={u}"

def q0 : Table (fun _ => 0) 0 := fun _ e => Fin.elim0 e
def qconst (n : ℕ) : Table (fun _ => 3) n := fun _ _ => 1
def qdistinct : Table (fun _ => 4) 2 := fun i e =>
  if i.val = 2 ∧ e.val = 1 then 0 else 3
def qbinary (k : ℕ) : Table (fun _ => 4) 4 := fun i e =>
  let x := e.val / 2
  let y := e.val % 2
  if i.val ≥ k then 3
  else if (if i.val = 0 then x else if i.val = 1 then y else (x + y) % 2) = 0 then 3 else 1

#eval check "empty" 1 q0 (fun _ => (0 : ZMod 1)) true true
#eval check "conflicting" 6 (qconst 2) (fun e => (e.val : ZMod 2)) false false
#eval check "duplicates" 12 (qconst 2) (fun _ => (2 : ZMod 4)) true true
#eval check "unused" 12 qdistinct (fun e => (e.val : ZMod 6)) true true
#eval check "outside hypotheses" 3 (qconst 1) (fun _ => (1 : ZMod 2)) true false
#eval check "padded CHSH" 8 (qbinary 2) (fun e => if e.val = 3 then (1 : ZMod 2) else 0) false false
#eval check "padded GHZ" 8 (qbinary 3) (fun e => if e.val = 0 then (0 : ZMod 2) else 1) true true

end ReductionTests
