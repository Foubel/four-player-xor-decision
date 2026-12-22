import Xor4.Central
import Xor4.Criterion
/-! An actual decision function on a four-question table, positive weights arbitrary.
Lists encode generating families of lattices rather than rational bases. -/
namespace Xor4.Algorithm
open Xor4.Quantum Xor4.Quantum.ClassTwo Xor4.Eliminate
open scoped commutatorElement

variable {n r : ℕ} {d : Fin 4 → ℕ}
def allPairs (m : ℕ) : List (Pair m) :=
  ((List.finRange m).product (List.finRange m)).filterMap
    (fun k => if h : k.1 < k.2 then some ⟨k,h⟩ else none)

theorem mem_allPairs {m : ℕ} (a : Pair m) : a ∈ allPairs m := by
  apply List.mem_filterMap.mpr
  refine ⟨a.val,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,?_⟩
  rw [dite_eq_left a.property]

def coord (n : ℕ) (d : Fin 4 → ℕ) (i : Fin 4) (k : Pair (d i)) : Data d n →+ ℤ where
  toFun x := x.1 i k
  map_zero' := rfl
  map_add' _ _ := rfl

def areaRows (n : ℕ) (d : Fin 4 → ℕ) : List (Data d n →+ ℤ) :=
  (List.finRange 4).flatMap fun i => (allPairs (d i)).map (coord n d i)

theorem area_spec (v : Data d n) :
    (∀ f ∈ areaRows n d, f v = 0) ↔ v.1 = 0 := by
  constructor
  · intro h
    funext i k
    exact h (coord n d i k) (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,mem_allPairs k,rfl⟩⟩)
  · intro h f hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    change v.1 i j = 0
    rw [h]; rfl

variable (g : Fin n → Columns d ℤ)

def finalRows := rows (areaRows n d) (generating g)

theorem final_spec (v : Data d n) :
    v ∈ lattice (finalRows g) ↔
      ∃ w : W n, FreeGroup.lift g w = 1 ∧ v = (0,counts w) := by
  rw [finalRows,rows_spec,area_spec,central_spec]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,e⟩
    exact ⟨w,columns_ext hw e,Prod.ext e rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,by rw [marg,hw]; rfl,by rw [pair,hw]; rfl⟩,rfl⟩

def testPhase (t : Fin n → ZMod r) (v : Data d n) : ZMod r :=
  ∑ e, v.2 e • t e

def chargeHom (t : Fin n → ZMod r) : Data d n →+ ZMod r where
  toFun := testPhase t
  map_zero' := by simp [testPhase]
  map_add' x y := by simp only [testPhase, Prod.snd_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem test_score (t : Fin n → ZMod r) (w : W n) :
    testPhase (d := d) t (0,counts w) = 0 ↔ score t w = 1 := by
  rw [abelian_formula (score t) w]
  simp only [score,FreeGroup.lift_apply_of]
  rfl

def accepts (t : Fin n → ZMod r) : Bool :=
  (finalRows g).all fun v => decide (testPhase t v = 0)

theorem accepts_iff (t : Fin n → ZMod r) :
    accepts g t = true ↔ ∀ w : W n, FreeGroup.lift g w = 1 → score t w = 1 := by
  have E : accepts g t = true ↔
      lattice (finalRows g) ≤ (chargeHom (d := d) t).ker := by
    rw [lattice_le,accepts,List.all_eq_true]
    simp only [decide_eq_true_eq, AddMonoidHom.mem_ker]
    rfl
  rw [E]
  constructor
  · intro h w hw
    exact (test_score (d := d) t w).mp (h ((final_spec g _).mpr ⟨w,hw,rfl⟩))
  · intro h v hv
    obtain ⟨w,hw,rfl⟩ := (final_spec g v).mp hv
    exact (test_score (d := d) t w).mpr (h w hw)


/-- The executable test. Input columns are indexed by Fin n. Each reader i
has its own finite alphabet Fin (d i), with no surjectivity restriction. -/
def decideGame (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :=
  accepts (d := d) (fun e i => letter (q i e)) t

theorem concrete_ker (q : (i : Fin 4) → Fin n → Fin (d i)) (w : W n) :
    FreeGroup.lift (fun e i => letter (q i e)) w = (1 : Columns d ℤ) ↔ classTwoWord q w := by
  let ℓ : Fin n → Columns d ℤ := fun e i => letter (q i e)
  have he (i : Fin 4) : (FreeGroup.lift ℓ w) i = enc (d i) (FreeGroup.map (q i) w) := by
    induction w using FreeGroup.induction_on with
    | of j => simp [ℓ]
    | one => simp
    | inv_of j h => simp only [map_inv,Pi.inv_apply,h]
    | mul x y h e => simp only [map_mul,Pi.mul_apply,h,e]
  change FreeGroup.lift ℓ w = 1 ↔ _
  rw [funext_iff]
  simp only [he,Pi.one_apply,cell_faithful,classTwoWord]

theorem decide_valid (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :
    decideGame q t = true ↔ Valid q t := by
  rw [decideGame,accepts_iff]
  simp only [concrete_ker,Valid]

variable [NeZero n] [NeZero r]

theorem decide_value (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r)
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    decideGame q t = true ↔ ValueOne q t p :=
  (decide_valid q t).trans (value_iff_valid q t p hp).symm

theorem decide_tensor (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :
    decideGame q t = true ↔ TensorPerfect q t :=
  (decide_valid q t).trans (perfect_iff_valid q t).symm

theorem decide_protocol (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r)
    (h : decideGame q t = true) : FiniteProtocol q t :=
  (valid_strategy q t ((decide_valid q t).mp h)).2

#print axioms decide_value
#print axioms decide_tensor
#print axioms decide_protocol
end Xor4.Algorithm
