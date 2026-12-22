import Xor4

/-! Unsigned word operations. The two unused arguments of a unary operation
and the unused argument of a binary operation have no effect. -/
namespace Bits

inductive Op where
  | zero | one | copy | add | sub | mul | div | mod | eq | lt | le | sel
  deriving DecidableEq, Repr

/-- Exact natural-number semantics, including zero-divisor conventions
`x / 0 = 0` and `x % 0 = x`. A nonzero selector chooses `y`. -/
def Op.eval (o : Op) (x y z : ℕ) : ℕ :=
  match o with
  | .zero => 0
  | .one => 1
  | .copy => x
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .eq => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .sel => if x = 0 then z else y

/-- Upper bound on fan-in-three Boolean gates for one unsigned operation. -/
def gateBound (w : ℕ) : ℕ := 256 * (w + 1)^2

end Bits
