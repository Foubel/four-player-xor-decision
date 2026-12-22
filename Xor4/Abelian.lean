import Xor4.Relations
import Xor4.Cells
/-! An integral criterion for a normal subgroup of a free group to contain a word. -/
namespace Xor4
noncomputable section
open Subgroup
open scoped commutatorElement

variable {E V : Type} [CommGroup V]

def counts (w : FreeGroup E) := (exponents E w).toAdd

@[simp] theorem counts_mul (x y : FreeGroup E) : counts (x*y) = counts x + counts y := by
  simp [counts]
@[simp] theorem counts_one : counts (1 : FreeGroup E) = 0 := by simp [counts]
@[simp] theorem counts_inv (x : FreeGroup E) : counts x⁻¹ = -counts x := by simp [counts]
@[simp] theorem counts_of [DecidableEq E] (x y : E) :
    counts (FreeGroup.of x) y = if y = x then 1 else 0 := by
  simp [counts,exponents]

theorem abelian_formula [Fintype E] (f : FreeGroup E →* V) (x : FreeGroup E) :
    f x = ∏ i : E, (f (FreeGroup.of i)) ^ counts x i := by
  classical
  induction x using FreeGroup.induction_on with
  | one => simp
  | of i =>
    simp only [counts_of]
    simp [apply_ite]
  | inv_of i h =>
    rw [map_inv,h,counts_inv]
    simp only [Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]
  | mul x y h e =>
    rw [map_mul,h,e,counts_mul]
    simp only [Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem letter_center (P : Subgroup (FreeGroup E)) [P.Normal]
    (k : ∀ i j : E, ⁅FreeGroup.of i,FreeGroup.of j⁆ ∈ P) (i : E) :
    QuotientGroup.mk' P (FreeGroup.of i) ∈ center (FreeGroup E ⧸ P) := by
  let q := QuotientGroup.mk' P
  rw [mem_center_iff]
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective P y
  change Commute (q x) (q (FreeGroup.of i))
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | of j =>
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (k j i)
  | inv_of i h => rw [map_inv]; exact h.inv_left
  | mul x y h e => rw [map_mul]; exact h.mul_left e

scoped instance centerComm {G : Type} [Group G] : CommGroup (center G) :=
  { (center G).toGroup with mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 x) }

theorem normal_contains [Fintype E] (P : Subgroup (FreeGroup E)) [P.Normal]
    (k : ∀ i j : E, ⁅FreeGroup.of i,FreeGroup.of j⁆ ∈ P) {w : FreeGroup E} (hw : counts w = 0) :
    w ∈ P := by
  let q := QuotientGroup.mk' P
  let f := FreeGroup.lift fun i => (⟨q (FreeGroup.of i),letter_center P k i⟩ : center (FreeGroup E ⧸ P))
  have he : (center (FreeGroup E ⧸ P)).subtype.comp f = q := by
    apply FreeGroup.ext_hom
    intro i
    simp [f]
  have e : f w = 1 := by rw [abelian_formula (V := center (FreeGroup E ⧸ P)) f w,hw]; simp
  apply (QuotientGroup.eq_one_iff _).mp
  change q w = 1
  rw [← he,MonoidHom.comp_apply,e,map_one]

end
end Xor4
