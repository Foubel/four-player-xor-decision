import Xor4.ByModulus

/-!
Eager evaluation of the modular decision procedure. The count vectors are
integral, including in the second kernel. Every generator of the reference
algorithm is retained in the same position, including zeros and repeats.
-/
namespace Xor4.Modular
open Xor4.Quantum Xor4.Quantum.ClassTwo
open Xor4.Algorithm (Vec packVec unpackVec unpackVec_packVec units letterColumns)
variable {n m r : ℕ} {d : Fin 4 → ℕ}

abbrev PackedEntry (m n : ℕ) := Array (Array (Array (ZMod m))) × Vector ℤ n

def packEntry (x : Entry d m n) : PackedEntry m n :=
  (Array.ofFn fun i : Fin 4 => Array.ofFn fun a : Fin (d i) =>
    Array.ofFn fun b : Fin (d i) => if h : a < b then x.1 i ⟨(a,b),h⟩ else 0,
   packVec x.2)

def unpackEntry (v : PackedEntry m n) : Entry d m n :=
  ((fun i k =>
     let M := v.1[i.val]?.getD #[]
     let row := M[k.val.1.val]?.getD #[]
     row[k.val.2.val]?.getD 0), unpackVec v.2)

@[simp] theorem unpackEntry_packEntry (x : Entry d m n) : unpackEntry (packEntry x) = x := by
  apply Prod.ext
  · funext i k
    simp only [unpackEntry,packEntry]
    simp [i.isLt,k.val.1.isLt,k.val.2.isLt,k.property]
  · exact unpackVec_packVec _

/-- Scalar multiplication in the second kernel uses ring multiplication
on residues to avoid repeated addition with a large integer index. -/
def scaleEntry (a : ℤ) (x : Entry d m n) : Entry d m n :=
  ((fun i j => (a : ZMod m) * x.1 i j),fun e => a * x.2 e)

theorem scaleEntry_eq (a : ℤ) (x : Entry d m n) : scaleEntry a x = a • x := by
  apply Prod.ext
  · funext i j
    simp [scaleEntry,zsmul_eq_mul]
  · funext e
    simp [scaleEntry,zsmul_eq_mul]

def scaleVec (a : ℤ) (x : Vec n) : Vec n := fun e => a * x e

theorem scaleVec_eq (a : ℤ) (x : Vec n) : scaleVec a x = a • x := by
  funext e
  simp [scaleVec]

section Eager
variable {V S : Type} [AddCommGroup V]
variable (pack : V → S) (unpack : S → V) (scale : ℤ → V → V)
variable (hu : ∀ x, unpack (pack x) = x) (hs : ∀ a x, scale a x = a • x)

/-- Materialize all coordinates whenever the gcd strictly decreases. -/
def fastUpdate (f : V →+ ZMod m) (p : ℕ × V) (x : V) : ℕ × V :=
  let a := (f x).val
  if p.1 ∣ a then p else
    (a.gcd p.1, unpack (pack (scale (a.gcdA p.1) x + scale (a.gcdB p.1) p.2)))

include hu hs in
theorem fastUpdate_eq (f : V →+ ZMod m) :
    fastUpdate pack unpack scale f = ModRows.update f := by
  funext p x
  simp only [fastUpdate,ModRows.update,hu,hs]

def fastStep (f : V →+ ZMod m) (L : List S) : List S :=
  let p := (L.map unpack).foldl (fastUpdate pack unpack scale f) (m,0)
  let projected := L.map fun u =>
    let x := unpack u
    let a := (f x).val
    if a = 0 then u else pack (x - scale (a / p.1 : ℕ) p.2)
  projected ++ [pack (scale (m / p.1 : ℕ) p.2)]

include hu hs in
theorem fastStep_eq (f : V →+ ZMod m) (L : List S) :
    (fastStep pack unpack scale f L).map unpack = ModRows.step f (L.map unpack) := by
  simp only [fastStep,fastUpdate_eq pack unpack scale hu hs,ModRows.step,ModRows.pivot,
    List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,hu,hs,natCast_zsmul]
  congr 2
  funext x
  simp only [ModRows.project]
  split <;> simp_all

def fastRows : List (V →+ ZMod m) → List S → List S
  | [], L => L
  | f :: R, L => fastRows R (fastStep pack unpack scale f L)

include hu hs in
theorem fastRows_eq (R : List (V →+ ZMod m)) (L : List S) :
    (fastRows pack unpack scale R L).map unpack = ModRows.rows R (L.map unpack) := by
  induction R generalizing L with
  | nil => rfl
  | cons f R ih => rw [fastRows,ModRows.rows,ih,fastStep_eq pack unpack scale hu hs]

def solve (R : List (V →+ ZMod m)) (L : List V) : List V :=
  (fastRows pack unpack scale R (L.map pack)).map unpack

include hu hs in
theorem solve_eq (R : List (V →+ ZMod m)) (L : List V) :
    solve pack unpack scale R L = ModRows.rows R L := by
  rw [solve,fastRows_eq pack unpack scale hu hs,List.map_map,
    show unpack ∘ pack = id from funext hu,List.map_id]

end Eager

/-- Sum one coordinate, by multiplication in the residue ring. -/
def fastMarginal (g : Fin n → Columns d (ZMod m)) (i : Fin 4) (j : Fin (d i)) :
    Vec n →+ ZMod m where
  toFun x := ∑ e, (x e : ZMod m) * (g e i).a j
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem fastMarginal_eq (g : Fin n → Columns d (ZMod m)) (i : Fin 4) :
    fastMarginal g i = marginal g i := by
  funext j
  apply AddMonoidHom.ext
  intro u
  change (∑ e, (u e : ZMod m) * (g e i).a j) = linear g u i j
  simp [linear,Finset.sum_apply,first,zsmul_eq_mul]

def fastConstraints (g : Fin n → Columns d (ZMod m)) : List (Vec n →+ ZMod m) :=
  (List.finRange 4).flatMap fun i => (List.finRange (d i)).map (fastMarginal g i)

theorem fastConstraints_eq (g : Fin n → Columns d (ZMod m)) :
    fastConstraints g = constraints g := by
  simp only [fastConstraints,fastMarginal_eq,constraints]

/-- Reduce the closed integral determinant formula for a commutator. -/
def fastCorrection (m : ℕ) (g : Fin n → Columns d ℤ) (e f : Fin n) : Entry d m n :=
  ((fun i k => ((Algorithm.fastCorrection g e f).1 i k : ZMod m)),0)

theorem fastCorrection_eq (m : ℕ) (g : Fin n → Columns d ℤ) (e : Fin n) :
    fastCorrection m g e = correction (reduceTable g m) e := by
  funext f
  apply Prod.ext
  · funext i k
    simp only [fastCorrection,Algorithm.fastCorrection_eq,correction,reduceTable,
      Function.comp_apply,← map_commutatorElement]
    rfl
  · rfl

/-- Use the integral closed formula and then reduce the product once.
This works over an even modulus as well. -/
def fastLift (m : ℕ) (g : Fin n → Columns d ℤ) (u : Vec n) : Entry d m n :=
  let v := Algorithm.fastLift g u
  ((fun i k => (v.1 i k : ZMod m)),u)

theorem fastLift_eq (m : ℕ) (g : Fin n → Columns d ℤ) :
    fastLift m g = liftData (reduceTable g m) := by
  funext u
  have he : ClassTwo.reduce d m (Algorithm.sortedValue g u) = sortedValue (reduceTable g m) u := by
    simp [Algorithm.sortedValue,sortedValue,map_list_prod,List.map_map,Function.comp_def,reduceTable]
  rw [fastLift,Algorithm.fastLift_eq,liftData,← he]
  rfl

/-- Two passes of eager elimination on the same lists as the reference
algorithm. The lifts between them use the actual integer counts. -/
def runFinalRows (m : ℕ) (g : Fin n → Columns d ℤ) : List (Entry d m n) :=
  let red := reduceTable g m
  let K := solve packVec unpackVec scaleVec (fastConstraints red) (units n)
  let L := K.map (fastLift m g) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fastCorrection m g i))
  solve packEntry unpackEntry scaleEntry (areaRows m n d) L

theorem runFinalRows_eq (m : ℕ) (g : Fin n → Columns d ℤ) :
    runFinalRows m g = finalRows (reduceTable g m) := by
  simp only [runFinalRows,fastConstraints_eq,fastLift_eq,fastCorrection_eq,
    solve_eq packVec unpackVec scaleVec unpackVec_packVec scaleVec_eq,
    solve_eq (V := Entry d m n) packEntry unpackEntry scaleEntry unpackEntry_packEntry scaleEntry_eq]
  rfl

def fastPhase (t : Fin n → ZMod r) (v : Entry d m n) : ZMod r :=
  ∑ e, (v.2 e : ZMod r) * t e

theorem fastPhase_eq (t : Fin n → ZMod r) (v : Entry d m n) :
    fastPhase t v = testPhase t v := by
  simp only [fastPhase,testPhase,zsmul_eq_mul]

def runTable (m : ℕ) (g : Fin n → Columns d ℤ) (t : Fin n → ZMod r) :=
  (runFinalRows m g).all fun v => decide (fastPhase t v = 0)

theorem runTable_eq (m : ℕ) (g : Fin n → Columns d ℤ) (t : Fin n → ZMod r) :
    runTable m g t = accepts (reduceTable g m) t := by
  simp only [runTable,runFinalRows_eq,fastPhase_eq,accepts]

def runModulus (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :=
  runTable (budget n r) (letterColumns q) t

theorem runModulus_eq (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :
    runModulus q t = viaModulus q t := runTable_eq _ _ _

theorem runModulus_decide [NeZero r]
    (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :
    runModulus q t = Algorithm.decideGame q t := by
  rw [runModulus_eq,viaModulus_eq]

theorem runModulus_spec [NeZero n] [NeZero r]
    (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r)
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    runModulus q t = true ↔ ValueOne q t p := by
  rw [runModulus_decide,Algorithm.decide_value q t p hp]

#print axioms runFinalRows_eq
#print axioms runModulus_eq
#print axioms runModulus_spec
end Xor4.Modular
