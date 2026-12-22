import Xor4.Linear
/-! Restoring the central coordinates by simultaneous commutators.
We compute a generating list, never a rational span. -/
namespace Xor4.Algorithm
open Xor4.Quantum.ClassTwo Xor4.Eliminate
open scoped commutatorElement

variable {n : ℕ} {d : Fin 4 → ℕ}
abbrev Data (d : Fin 4 → ℕ) (n : ℕ) := C d × Vec n

variable (g : Fin n → Columns d ℤ)
noncomputable def marg (w : W n) := first (FreeGroup.lift g w)
noncomputable def pair (w : W n) : Data d n := (second (FreeGroup.lift g w),counts w)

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

def pulled (P : AddSubgroup (Data d n)) : Subgroup (W n) where
  carrier := {x | marg g x = 0 ∧ pair g x ∈ P}
  one_mem' := ⟨marg_one g,by rw [pair_one]; exact P.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,e⟩
    exact ⟨by rw [marg_mul,hx,hy,zero_add],by rw [pair_mul g y hx]; exact P.add_mem h e⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    exact ⟨by rw [marg_inv,hx,neg_zero],by rw [pair_inv g hx]; exact P.neg_mem h⟩

instance (P : AddSubgroup (Data d n)) : (pulled g P).Normal where
  conj_mem := by
    rintro x ⟨h,hx⟩ y
    exact ⟨by rw [marg_mul,marg_mul,marg_inv,h,add_zero,add_neg_cancel],
      by rw [pair_conj g y h]; exact hx⟩

def feasible : AddSubgroup (Data d n) where
  carrier := {a | ∃ w, marg g w = 0 ∧ pair g w = a}
  zero_mem' := ⟨1,marg_one g,pair_one g⟩
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,by rw [marg_mul,hx,hy,zero_add],pair_mul g y hx⟩
  neg_mem' := by
    rintro a ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,by rw [marg_inv,hx,neg_zero],pair_inv g hx⟩

def images (P : AddSubgroup (Data d n)) : AddSubgroup (Vec n) where
  carrier := {a | ∃ w ∈ pulled g P, counts w = a}
  zero_mem' := ⟨1,(pulled g P).one_mem,counts_one⟩
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,(pulled g P).mul_mem hx hy,counts_mul x y⟩
  neg_mem' := by
    rintro a ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,(pulled g P).inv_mem hx,counts_inv x⟩


def liftData (u : Vec n) : Data d n := (second (sortedValue g u),u)

def correction (e f : Fin n) : Data d n := (second ⁅g e,g f⁆,0)

def generating : List (Data d n) :=
  (kernel g).map (liftData g) ++
  (List.finRange n).flatMap (fun i => (List.finRange n).map (correction g i))

theorem liftData_spec (u : Vec n) (hu : u ∈ kernel g) :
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

theorem generated_real : lattice (generating g) ≤ feasible g := by
  apply lattice_le.mpr
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨_,liftData_spec g u hu⟩
  · obtain ⟨i,_,e⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact ⟨_,corr_spec g i j⟩

theorem generated_all {x : W n} (hx : marg g x = 0) : pair g x ∈ lattice (generating g) := by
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

theorem central_spec : lattice (generating g) = feasible g := by
  apply le_antisymm (generated_real g)
  rintro _ ⟨x,hx,rfl⟩
  exact generated_all g hx

#print axioms central_spec
end Xor4.Algorithm
