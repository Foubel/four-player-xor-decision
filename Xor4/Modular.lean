import Xor4.ModRows
import Xor4.Decide
/-! Class-two reduction modulo a supplied positive modulus. Count vectors
remain integral, and each lift remembers its actual signed counts. -/
namespace Xor4.Modular
open Xor4.Quantum.ClassTwo
open Xor4.Eliminate (lattice lattice_le mem_lat)
open Xor4.Algorithm (Vec W unit units counts_unit lat_units ordered ordered_counts allPairs mem_allPairs)
open Xor4.ModRows (rows rows_spec)
open scoped commutatorElement

variable {n m r : ℕ} {d : Fin 4 → ℕ}
abbrev VA (d : Fin 4 → ℕ) (m : ℕ) := (i : Fin 4) → Fin (d i) → ZMod m
abbrev VC (d : Fin 4 → ℕ) (m : ℕ) := (i : Fin 4) → Pair (d i) → ZMod m
abbrev Entry (d : Fin 4 → ℕ) (m n : ℕ) := VC d m × Vec n
def first (x : Columns d (ZMod m)) : VA d m := fun i => (x i).a
def second (x : Columns d (ZMod m)) : VC d m := fun i => (x i).c
theorem columns_ext {x y : Columns d (ZMod m)} (ha : first x = first y)
    (hc : second x = second y) : x = y := by
  funext i
  exact Cell.ext (congrFun ha i) (congrFun hc i)

theorem cell_center {k : ℕ} {x : Cell k (ZMod m)} (h : x.a = 0) :
    x ∈ Subgroup.center (Cell k (ZMod m)) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply Cell.ext <;> funext i <;> simp [h,add_comm]

variable (g : Fin n → Columns d (ZMod m))

def linear (u : Vec n) : VA d m := ∑ e : Fin n, u e • first (g e)

theorem linear_add (x y : Vec n) : linear g (x+y) = linear g x + linear g y := by
  simp only [linear,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem linear_unit (e : Fin n) : linear g (unit e) = first (g e) := by
  simp [linear,unit,ite_smul]

theorem first_mul (x y : Columns d (ZMod m)) : first (x*y) = first x + first y := rfl
theorem first_inv (x : Columns d (ZMod m)) : first x⁻¹ = -first x := rfl

theorem linear_counts (w : W n) :
    linear g (counts w) = first (FreeGroup.lift g w) := by
  induction w using FreeGroup.induction_on with
  | one => simp [linear]; rfl
  | of i => rw [counts_unit,linear_unit,FreeGroup.lift_apply_of]
  | inv_of i h =>
    rw [counts_inv,map_inv,first_inv,←h]
    simp [linear,Finset.sum_neg_distrib]
  | mul x y h e => rw [counts_mul,linear_add,h,e,map_mul,first_mul]

def marginal (i : Fin 4) (j : Fin (d i)) : Vec n →+ ZMod m where
  toFun x := linear g x i j
  map_zero' := by simp [linear]
  map_add' x y := by rw [linear_add]; rfl

def constraints (g : Fin n → Columns d (ZMod m)) : List (Vec n →+ ZMod m) :=
  (List.finRange 4).flatMap fun i => (List.finRange (d i)).map (marginal g i)

def kernel (g : Fin n → Columns d (ZMod m)) := rows (constraints g) (units n)

theorem kernel_spec [NeZero m] (u : Vec n) :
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

def sortedValue (g : Fin n → Columns d (ZMod m)) (u : Vec n) : Columns d (ZMod m) :=
  ((List.finRange n).map fun i => g i ^ u i).prod

theorem ordered_value (u : Vec n) :
    FreeGroup.lift g (ordered u) = sortedValue g u := by
  simp [ordered,sortedValue,map_list_prod,List.map_map,Function.comp_def]

noncomputable def marg (w : W n) := first (FreeGroup.lift g w)
noncomputable def pair (w : W n) : Entry d m n := (second (FreeGroup.lift g w),counts w)

theorem marg_mul (x y : W n) : marg g (x*y) = marg g x + marg g y := by
  rw [marg,map_mul,first_mul]; rfl

theorem marg_inv (x : W n) : marg g x⁻¹ = -marg g x := by rw [marg,map_inv,first_inv]; rfl

theorem marg_one : marg g 1 = 0 := by rw [marg,map_one]; rfl
theorem pair_one : pair g 1 = 0 := by rw [pair,map_one,counts_one]; rfl

theorem pair_mul {x : W n} (y : W n) (hx : marg g x = 0) :
    pair g (x*y) = pair g x + pair g y := by
  rw [pair,map_mul,counts_mul]
  apply Prod.ext
  · funext i k
    have e : (FreeGroup.lift g x i).a = 0 := congrFun hx i
    simp [pair,second,e]
  · rfl

theorem pair_inv {x : W n} (hx : marg g x = 0) :
    pair g x⁻¹ = -pair g x := by
  have E := pair_mul g x⁻¹ hx
  rw [mul_inv_cancel,pair_one,eq_comm] at E
  exact eq_neg_of_add_eq_zero_right E

theorem pair_conj {x : W n} (y : W n) (hx : marg g x = 0) :
    pair g (y*x*y⁻¹) = pair g x := by
  have h : FreeGroup.lift g (y*x*y⁻¹) = FreeGroup.lift g x := by
    funext i
    have e : (FreeGroup.lift g x i).a = 0 := congrFun hx i
    simp only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply]
    exact conj_center (cell_center e) _
  rw [pair,h,counts_mul,counts_mul,counts_inv,add_comm (counts y),add_neg_cancel_right]
  rfl

def pulled (P : AddSubgroup (Entry d m n)) : Subgroup (W n) where
  carrier := {x | marg g x = 0 ∧ pair g x ∈ P}
  one_mem' := ⟨marg_one g,by rw [pair_one]; exact P.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,e⟩
    exact ⟨by rw [marg_mul,hx,hy,zero_add],by rw [pair_mul g y hx]; exact P.add_mem h e⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    exact ⟨by rw [marg_inv,hx,neg_zero],by rw [pair_inv g hx]; exact P.neg_mem h⟩

instance (P : AddSubgroup (Entry d m n)) : (pulled g P).Normal where
  conj_mem := by
    rintro x ⟨h,hx⟩ y
    exact ⟨by rw [marg_mul,marg_mul,marg_inv,h,add_zero,add_neg_cancel],
      by rw [pair_conj g y h]; exact hx⟩

def feasible : AddSubgroup (Entry d m n) where
  carrier := {a | ∃ w, marg g w = 0 ∧ pair g w = a}
  zero_mem' := ⟨1,marg_one g,pair_one g⟩
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,by rw [marg_mul,hx,hy,zero_add],pair_mul g y hx⟩
  neg_mem' := by
    rintro a ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,by rw [marg_inv,hx,neg_zero],pair_inv g hx⟩

def images (P : AddSubgroup (Entry d m n)) : AddSubgroup (Vec n) where
  carrier := {a | ∃ w ∈ pulled g P, counts w = a}
  zero_mem' := ⟨1,(pulled g P).one_mem,counts_one⟩
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,(pulled g P).mul_mem hx hy,counts_mul x y⟩
  neg_mem' := by
    rintro a ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,(pulled g P).inv_mem hx,counts_inv x⟩


def liftData (u : Vec n) : Entry d m n := (second (sortedValue g u),u)

def correction (e f : Fin n) : Entry d m n := (second ⁅g e,g f⁆,0)

def generating : List (Entry d m n) :=
  (kernel g).map (liftData g) ++
  (List.finRange n).flatMap (fun i => (List.finRange n).map (correction g i))

theorem liftData_spec [NeZero m] (u : Vec n) (hu : u ∈ kernel g) :
    marg g (ordered u) = 0 ∧ pair g (ordered u) = liftData g u := by
  constructor
  · rw [marg,← linear_counts,ordered_counts]
    exact (kernel_spec g u).mp (mem_lat hu)
  · rw [pair,ordered_value,ordered_counts]; rfl

theorem corr_spec (i j : Fin n) :
    marg g (basic i j) = 0 ∧ pair g (basic i j) = correction g i j := by
  constructor
  · rw [marg,← linear_counts,counts_comm]
    simp [linear]
  · rw [pair,basic,map_commutatorElement,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,
      counts_comm]; rfl

theorem generated_real [NeZero m] : lattice (generating g) ≤ feasible g := by
  apply lattice_le.mpr
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨_,liftData_spec g u hu⟩
  · obtain ⟨i,_,e⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact ⟨_,corr_spec g i j⟩

theorem generated_all [NeZero m] {x : W n} (hx : marg g x = 0) : pair g x ∈ lattice (generating g) := by
  let L := lattice (generating g)
  have incl : lattice (kernel g) ≤ images g L := by
    apply lattice_le.mpr
    intro u hu
    obtain ⟨h,e⟩ := liftData_spec g u hu
    refine ⟨ordered u,⟨h,?_⟩,ordered_counts u⟩
    rw [e]
    exact mem_lat (List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩))
  have cp : ∀ i j, basic i j ∈ pulled g L := by
    intro i j
    obtain ⟨h,e⟩ := corr_spec g i j
    refine ⟨h,?_⟩
    rw [e]
    exact mem_lat (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩))
  have hcount : counts x ∈ lattice (kernel g) :=
    (kernel_spec g _).mpr ((linear_counts g x).trans hx)
  obtain ⟨y,hy,eq⟩ := incl hcount
  have E : counts (x * y⁻¹) = 0 := by rw [counts_mul,counts_inv,eq,add_neg_cancel]
  have h : x ∈ pulled g L := by
    simpa using (pulled g L).mul_mem (normal_contains _ cp E) hy
  exact h.2

theorem central_spec [NeZero m] : lattice (generating g) = feasible g := by
  apply le_antisymm (generated_real g)
  rintro _ ⟨x,hx,rfl⟩
  exact generated_all g hx

def coord (m n : ℕ) (d : Fin 4 → ℕ) (i : Fin 4) (k : Pair (d i)) : Entry d m n →+ ZMod m where
  toFun x := x.1 i k
  map_zero' := rfl
  map_add' _ _ := rfl

def areaRows (m n : ℕ) (d : Fin 4 → ℕ) : List (Entry d m n →+ ZMod m) :=
  (List.finRange 4).flatMap fun i => (allPairs (d i)).map (coord m n d i)

theorem area_spec (v : Entry d m n) :
    (∀ f ∈ areaRows m n d, f v = 0) ↔ v.1 = 0 := by
  constructor
  · intro h
    funext i k
    exact h (coord m n d i k) (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,mem_allPairs k,rfl⟩⟩)
  · intro h f hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    change v.1 i j = 0
    rw [h]; rfl

variable (g : Fin n → Columns d (ZMod m))

def finalRows := rows (areaRows m n d) (generating g)

theorem final_spec [NeZero m] (v : Entry d m n) :
    v ∈ lattice (finalRows g) ↔
      ∃ w : W n, FreeGroup.lift g w = 1 ∧ v = (0,counts w) := by
  rw [finalRows,rows_spec,area_spec,central_spec]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,e⟩
    exact ⟨w,columns_ext hw e,Prod.ext e rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,by rw [marg,hw]; rfl,by rw [pair,hw]; rfl⟩,rfl⟩

def testPhase (t : Fin n → ZMod r) (v : Entry d m n) : ZMod r :=
  ∑ e, v.2 e • t e

def chargeHom (t : Fin n → ZMod r) : Entry d m n →+ ZMod r where
  toFun := testPhase t
  map_zero' := by simp [testPhase]
  map_add' x y := by simp only [testPhase, Prod.snd_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem test_score (m : ℕ) (t : Fin n → ZMod r) (w : W n) :
    testPhase (m := m) (d := d) t (0,counts w) = 0 ↔ score t w = 1 := by
  rw [abelian_formula (score t) w]
  simp only [score,FreeGroup.lift_apply_of]
  rfl

def accepts (t : Fin n → ZMod r) : Bool :=
  (finalRows g).all fun v => decide (testPhase t v = 0)

theorem accepts_iff [NeZero m] (t : Fin n → ZMod r) :
    accepts g t = true ↔ ∀ w : W n, FreeGroup.lift g w = 1 → score t w = 1 := by
  have E : accepts g t = true ↔
      lattice (finalRows g) ≤ (chargeHom (m := m) (d := d) t).ker := by
    rw [lattice_le,accepts,List.all_eq_true]
    simp only [decide_eq_true_eq, AddMonoidHom.mem_ker]
    rfl
  rw [E]
  constructor
  · intro h w hw
    exact (test_score (m := m) (d := d) t w).mp (h ((final_spec g _).mpr ⟨w,hw,rfl⟩))
  · intro h v hv
    obtain ⟨w,hw,rfl⟩ := (final_spec g v).mp hv
    exact (test_score (m := m) (d := d) t w).mpr (h w hw)



#print axioms accepts_iff
end Xor4.Modular
