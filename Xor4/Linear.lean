import Xor4.Eliminate
import Xor4.Collect
/-! Effective computation of the lattice of first-coordinate relations. -/
namespace Xor4.Algorithm
open Xor4.Quantum.ClassTwo Xor4.Eliminate
open scoped commutatorElement

variable {n : ℕ} {d : Fin 4 → ℕ}
abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev W (n : ℕ) := FreeGroup (Fin n)

def unit (i : Fin n) : Vec n := fun j => if j = i then 1 else 0
def units (n : ℕ) := (List.finRange n).map unit

theorem counts_unit (i : Fin n) : counts (FreeGroup.of i) = unit i :=
  funext (counts_of i)

theorem lat_units (w : W n) : counts w ∈ lattice (units n) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => rw [counts_unit]; exact mem_lat (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  | inv_of i h => rw [counts_inv]; exact (lattice _).neg_mem h
  | mul x y h e => rw [counts_mul]; exact (lattice _).add_mem h e

noncomputable def ordered (u : Vec n) : W n :=
  ((List.finRange n).map fun i => FreeGroup.of i ^ u i).prod

theorem ordered_counts (u : Vec n) : counts (ordered u) = u := by
  unfold ordered counts
  rw [map_list_prod,List.map_map,← List.prod_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]
  simp only [Function.comp_apply,map_zpow]
  change ∑ i, u i • counts (FreeGroup.of i) = u
  funext j
  simp [Finset.sum_apply,apply_ite]

variable (g : Fin n → Columns d ℤ)

def linear (u : Vec n) : A d := ∑ e : Fin n, u e • first (g e)

theorem linear_add (x y : Vec n) : linear g (x+y) = linear g x + linear g y := by
  simp only [linear,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem linear_unit (e : Fin n) : linear g (unit e) = first (g e) := by
  simp [linear,unit,ite_smul]

theorem first_mul (x y : Columns d ℤ) : first (x*y) = first x + first y := rfl
theorem first_inv (x : Columns d ℤ) : first x⁻¹ = -first x := rfl

theorem linear_counts (w : W n) :
    linear g (counts w) = first (FreeGroup.lift g w) := by
  induction w using FreeGroup.induction_on with
  | one => simp [linear]; rfl
  | of i => rw [counts_unit,linear_unit,FreeGroup.lift_apply_of]
  | inv_of i h =>
    rw [counts_inv,map_inv,first_inv,←h]
    simp [linear,Finset.sum_neg_distrib]
  | mul x y h e => rw [counts_mul,linear_add,h,e,map_mul,first_mul]

def marginal (i : Fin 4) (j : Fin (d i)) : Vec n →+ ℤ where
  toFun x := linear g x i j
  map_zero' := by simp [linear]
  map_add' x y := by rw [linear_add]; rfl

def constraints (g : Fin n → Columns d ℤ) : List (Vec n →+ ℤ) :=
  (List.finRange 4).flatMap fun i => (List.finRange (d i)).map (marginal g i)

def kernel (g : Fin n → Columns d ℤ) := rows (constraints g) (units n)

theorem kernel_spec (u : Vec n) :
    u ∈ lattice (kernel g) ↔ linear g u = 0 := by
  rw [kernel,rows_spec]
  constructor
  · intro h
    funext i j
    exact h.2 (marginal g i j) (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)
  · intro h
    refine ⟨by simpa only [ordered_counts] using lat_units (ordered u),?_⟩
    intro f hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    change linear g u i j = 0
    rw [h]; rfl

def sortedValue (g : Fin n → Columns d ℤ) (u : Vec n) : Columns d ℤ :=
  ((List.finRange n).map fun i => g i ^ u i).prod

theorem ordered_value (u : Vec n) :
    FreeGroup.lift g (ordered u) = sortedValue g u := by
  simp [ordered,sortedValue,map_list_prod,List.map_map,Function.comp_def]

#print axioms kernel_spec
end Xor4.Algorithm
