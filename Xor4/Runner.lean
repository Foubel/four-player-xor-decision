import Xor4.Decide
/-!
The decision procedure with eager storage between integer elimination steps.
All maps back to the mathematical objects are total. Their left inverse laws
give equality of the actual lists of generators, including order and repetitions.
-/
namespace Xor4.Algorithm
open Xor4.Quantum Xor4.Quantum.ClassTwo Xor4.Eliminate

variable {n r : ℕ} {d : Fin 4 → ℕ}

/-- An array with a statically known length. -/
def packVec (v : Vec n) : Vector ℤ n := Vector.ofFn v

def unpackVec (v : Vector ℤ n) : Vec n := fun i => v[i.val]

@[simp] theorem unpackVec_packVec (v : Vec n) : unpackVec (packVec v) = v := by
  funext i
  simp [unpackVec,packVec]

/-- Store the integer entries, with zeros outside the strict upper triangles. -/
abbrev PackedData (n : ℕ) := Array (Array (Array ℤ)) × Vector ℤ n

def packData (x : Data d n) : PackedData n :=
  (Array.ofFn fun i : Fin 4 => Array.ofFn fun a : Fin (d i) =>
    Array.ofFn fun b : Fin (d i) => if h : a < b then x.1 i ⟨(a,b),h⟩ else 0,
   packVec x.2)

def unpackData (v : PackedData n) : Data d n :=
  ((fun i k =>
     let M := v.1[i.val]?.getD #[]
     let row := M[k.val.1.val]?.getD #[]
     row[k.val.2.val]?.getD 0), unpackVec v.2)

@[simp] theorem unpackData_packData (x : Data d n) : unpackData (packData x) = x := by
  apply Prod.ext
  · funext i k
    simp only [unpackData,packData]
    simp [i.isLt,k.val.1.isLt,k.val.2.isLt,k.property]
  · exact unpackVec_packVec _

variable {V S : Type} [AddCommGroup V]

/-- Most Bézout coefficients are zero or one in sparse systems. -/
def combine (a b : ℤ) (x y : V) : V :=
  if a = 0 then (if b = 1 then y else b • y)
  else if b = 0 then (if a = 1 then x else a • x)
  else a • x + b • y

theorem combine_eq (a b : ℤ) (x y : V) : combine a b x y = a • x + b • y := by
  unfold combine
  split_ifs <;> simp_all

/-- Cache the image of the pivot under the current functional. -/
def cachedPivot (f : V →+ ℤ) : List V → ℤ × V
  | [] => (0,0)
  | x :: L =>
    let t := cachedPivot f L
    let a := f x
    (a.gcd t.1,combine (a.gcdA t.1) (a.gcdB t.1) x t.2)

theorem cachedPivot_eq (f : V →+ ℤ) (L : List V) :
    cachedPivot f L = (f (pivot f L),pivot f L) := by
  induction L with
  | nil => simp [cachedPivot,pivot]
  | cons x L h =>
    simp only [cachedPivot,combine_eq,h,pivot,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,
      Int.gcd_eq_gcd_ab]
    rw [mul_comm _ (f x),mul_comm _ (f (pivot f L))]

/-- Read a generator only for arithmetic. Retain the stored generator if
the projection does not change it. -/
def runStep (pack : V → S) (unpack : S → V) (f : V →+ ℤ) (L : List S) : List S :=
  let p := cachedPivot f (L.map unpack)
  let z := p.1
  if z = 0 then L else
    let b := pack p.2
    L.map fun u =>
      let x := unpack u
      let a := f x
      if a = 0 then u else pack (x - (a / z) • unpack b)

theorem runStep_eq (pack : V → S) (unpack : S → V) (h : ∀ x, unpack (pack x) = x)
    (f : V →+ ℤ) (L : List S) :
    (runStep pack unpack f L).map unpack = step f (L.map unpack) := by
  simp only [runStep,step,cachedPivot_eq]
  split
  · rename_i hz
    have e : Eliminate.project f (pivot f (L.map unpack)) = id := by
      funext a
      simp [Eliminate.project,hz]
    rw [e,List.map_id]
  · simp only [List.map_map,Function.comp_def,h]
    congr 1
    funext x
    simp only [Eliminate.project]
    split <;> simp_all

def runRows (pack : V → S) (unpack : S → V) : List (V →+ ℤ) → List S → List S
  | [], L => L
  | f :: R, L => runRows pack unpack R (runStep pack unpack f L)

theorem runRows_eq (pack : V → S) (unpack : S → V) (h : ∀ x, unpack (pack x) = x)
    (R : List (V →+ ℤ)) (L : List S) :
    (runRows pack unpack R L).map unpack = rows R (L.map unpack) := by
  induction R generalizing L with
  | nil => rfl
  | cons f R ih => rw [runRows,rows,ih,runStep_eq pack unpack h]

def solve (pack : V → S) (unpack : S → V) (R : List (V →+ ℤ)) (L : List V) : List V :=
  (runRows pack unpack R (L.map pack)).map unpack

theorem solve_eq (pack : V → S) (unpack : S → V) (h : ∀ x, unpack (pack x) = x)
    (R : List (V →+ ℤ)) (L : List V) : solve pack unpack R L = rows R L := by
  rw [solve,runRows_eq pack unpack h,List.map_map,show unpack ∘ pack = id from funext h,List.map_id]

/-- Closed coordinate formula for nonnegative powers. The division is
performed on an even integer, as witnessed by `Cell.twice_c_pow`. -/
def cellNatPower (x : Cell n ℤ) (m : ℕ) : Cell n ℤ :=
  ⟨fun i => (m : ℤ) * x.a i,
   fun k => ((m : ℤ) *
     (2 * x.c k + ((m : ℤ) - 1) * x.a k.val.1 * x.a k.val.2)) / 2⟩

theorem cellNatPower_eq (x : Cell n ℤ) (m : ℕ) : cellNatPower x m = x ^ m := by
  apply Cell.ext
  · funext i
    exact (Cell.a_pow x m i).symm
  · funext k
    simp only [cellNatPower,← Cell.twice_c_pow]
    omega

def cellPower (x : Cell n ℤ) : ℤ → Cell n ℤ
  | .ofNat m => cellNatPower x m
  | .negSucc m => (cellNatPower x (m + 1))⁻¹

theorem cellPower_eq (x : Cell n ℤ) (z : ℤ) : cellPower x z = x ^ z := by
  cases z with
  | ofNat m => simp [cellPower,cellNatPower_eq]
  | negSucc m => rw [cellPower,cellNatPower_eq,zpow_negSucc]

def fastLift (g : Fin n → Columns d ℤ) (u : Vec n) : Data d n :=
  (second ((List.finRange n).map fun e => fun i => cellPower (g e i) (u e)).prod,u)

theorem fastLift_eq (g : Fin n → Columns d ℤ) : fastLift g = liftData g := by
  funext u
  have he (e : Fin n) : (fun i => cellPower (g e i) (u e)) = g e ^ u e := by
    funext i
    rw [cellPower_eq,Pi.pow_apply]
  rw [fastLift,funext he]
  rfl

def fastCorrection (g : Fin n → Columns d ℤ) (e f : Fin n) : Data d n :=
  ((fun i k =>
     (g e i).a k.val.1 * (g f i).a k.val.2 -
     (g f i).a k.val.1 * (g e i).a k.val.2),0)

theorem fastCorrection_eq (g : Fin n → Columns d ℤ) (e : Fin n) :
    fastCorrection g e = correction g e := by
  funext f
  apply Prod.ext
  · funext i k
    exact (cell_bracket (g e i) (g f i) k).symm
  · rfl

/-- Sum one integer coordinate directly, without allocating a function-valued sum. -/
def fastMarginal (g : Fin n → Columns d ℤ) (i : Fin 4) (j : Fin (d i)) : Vec n →+ ℤ where
  toFun x := ∑ e, x e * (g e i).a j
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem fastMarginal_eq (g : Fin n → Columns d ℤ) (i : Fin 4) :
    fastMarginal g i = marginal g i := by
  funext j
  apply AddMonoidHom.ext
  intro u
  change (∑ e, u e * (g e i).a j) = linear g u i j
  simp [linear,Finset.sum_apply,first]

def fastConstraints (g : Fin n → Columns d ℤ) : List (Vec n →+ ℤ) :=
  (List.finRange 4).flatMap fun i => (List.finRange (d i)).map (fastMarginal g i)

theorem fastConstraints_eq (g : Fin n → Columns d ℤ) : fastConstraints g = constraints g := by
  simp only [fastConstraints,fastMarginal_eq,constraints]

/-- The order and multiplicity of the generators agree with `finalRows`. -/
def runFinalRows (g : Fin n → Columns d ℤ) : List (Data d n) :=
  let K := solve packVec unpackVec (fastConstraints g) (units n)
  let L := K.map (fastLift g) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fastCorrection g i))
  solve packData unpackData (areaRows n d) L

theorem runFinalRows_eq (g : Fin n → Columns d ℤ) : runFinalRows g = finalRows g := by
  simp only [runFinalRows,fastConstraints_eq,fastLift_eq,fastCorrection_eq,
    solve_eq packVec unpackVec unpackVec_packVec,solve_eq packData unpackData unpackData_packData]
  rfl

def runTable (g : Fin n → Columns d ℤ) (t : Fin n → ZMod r) :=
  (runFinalRows g).all fun v => decide (testPhase t v = 0)

theorem runTable_eq (g : Fin n → Columns d ℤ) (t : Fin n → ZMod r) :
    runTable g t = accepts g t := by
  rw [runTable,runFinalRows_eq,accepts]

def runGame (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :=
  runTable (d := d) (fun e i => letter (q i e)) t

theorem runGame_eq (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :
    runGame q t = decideGame q t :=
  runTable_eq _ _

theorem runGame_spec [NeZero n] [NeZero r]
    (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r)
    (p : Fin n → ℝ) (hp : ∀ e, 0 < p e) :
    runGame q t = true ↔ ValueOne q t p := by
  rw [runGame_eq,decide_value q t p hp]

#print axioms runGame_eq
#print axioms runGame_spec
end Xor4.Algorithm
