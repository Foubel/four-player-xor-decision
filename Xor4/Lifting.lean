import Xor4.Intersection
/-! Correct four simultaneous class-two identities by a single element of gamma three. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]
theorem FreeQuot.top : FreeQuot (⊤ : Subgroup G) := by
  have E : ∀ x : FreeGroup Empty, x = 1 := by
    intro x
    induction x using FreeGroup.induction_on with
    | of i => cases i
    | one => rfl
    | inv_of i h => cases i
    | mul x y h e => simp [h,e]
  exact ⟨Empty,inferInstance,1,fun x => ⟨1,(E x).symm⟩,by ext; simp⟩

variable {A B C D : Subgroup G} [A.Normal] [B.Normal] [C.Normal] [D.Normal]
set_option linter.unusedSectionVars false

theorem image_join (A D : Subgroup G) [D.Normal] :
    (A ⊔ D).map (QuotientGroup.mk' D) = A.map (QuotientGroup.mk' D) := by
  rw [Subgroup.map_sup,sup_eq_left]
  rw [Subgroup.map_le_iff_le_comap,Subgroup.comap_map_eq,QuotientGroup.ker_mk']
  exact le_sup_right

theorem projecting (A B D : Subgroup G) [D.Normal] (h : A ⊔ B ⊔ D = ⊤) :
    A.map (QuotientGroup.mk' D) ⊔ B.map (QuotientGroup.mk' D) = ⊤ := by
  rw [← Subgroup.map_sup,← image_join,h,map_top_of_surjective _ (QuotientGroup.mk'_surjective D)]

theorem FreeQuot.project (h : FreeQuot (A ⊔ D)) :
    FreeQuot (A.map (QuotientGroup.mk' D)) := by
  rw [← image_join]
  exact h.factor le_sup_right

theorem correct_last
    (fa : FreeQuot (A ⊔ D)) (fb : FreeQuot (B ⊔ D)) (fc : FreeQuot (C ⊔ D))
    (hab : A ⊔ B ⊔ D = ⊤) (hac : A ⊔ C ⊔ D = ⊤) (hbc : B ⊔ C ⊔ D = ⊤)
    {w : G} (h : w ∈ A ⊓ B ⊓ C) (hd : w ∈ D ⊔ lower3 G) :
    w ∈ A ⊓ B ⊓ C ⊓ D ⊔ lower3 G := by
  let q := QuotientGroup.mk' D
  have hq := QuotientGroup.mk'_surjective D
  let : (A.map q).Normal := Subgroup.Normal.map inferInstance q hq
  let : (B.map q).Normal := Subgroup.Normal.map inferInstance q hq
  let : (C.map q).Normal := Subgroup.Normal.map inferInstance q hq
  have hw : q w ∈ lower3 (G ⧸ D) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp hd
    have e : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    rw [map_mul,e,one_mul]
    exact lower3_map_le q ⟨y,hy,rfl⟩
  have hj := intersection fa.project fb.project fc.project
    (projecting A B D hab) (projecting A C D hac) (projecting B C D hbc)
    hw ⟨w,h.1.1,rfl⟩ ⟨w,h.1.2,rfl⟩ ⟨w,h.2,rfl⟩
  rw [← J_map] at hj
  obtain ⟨z,hz,he⟩ := hj
  have hz' : z ∈ A ⊓ B ⊓ C := ⟨⟨J_le_A hz,J_le_B hz⟩,J_le_C hz⟩
  have hD : w * z⁻¹ ∈ D := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (w * z⁻¹) = 1
    change q z = q w at he
    rw [map_mul,map_inv,he,mul_inv_cancel]
  exact mem_sup_of_normal_right.mpr ⟨w*z⁻¹,⟨(A ⊓ B ⊓ C).mul_mem h ((A ⊓ B ⊓ C).inv_mem hz'),hD⟩,
    z,J_le_lower3 hz,inv_mul_cancel_right w z⟩

theorem correct_next
    (fa : FreeQuot (A ⊔ D)) (fb : FreeQuot (B ⊔ D)) (fc : FreeQuot (C ⊔ D))
    (hab : A ⊔ B ⊔ D = ⊤) (hac : A ⊔ C ⊔ D = ⊤) (hbc : B ⊔ C ⊔ D = ⊤)
    {w : G} (h : w ∈ A ⊓ B ⊓ C ⊔ lower3 G) (hd : w ∈ D ⊔ lower3 G) :
    w ∈ A ⊓ B ⊓ C ⊓ D ⊔ lower3 G := by
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_sup_of_normal_right.mp h
  have h1 := correct_last fa fb fc hab hac hbc hx
    (((D ⊔ lower3 G).mul_mem_cancel_right ((le_sup_right : lower3 G ≤ D ⊔ lower3 G) hz)).mp hd)
  exact mul_mem h1 ((le_sup_right : lower3 G ≤ A ⊓ B ⊓ C ⊓ D ⊔ lower3 G) hz)

theorem lift_reduced
    (fab : FreeQuot (A ⊔ B)) (fac : FreeQuot (A ⊔ C)) (fbc : FreeQuot (B ⊔ C))
    (fad : FreeQuot (A ⊔ D)) (fbd : FreeQuot (B ⊔ D)) (fcd : FreeQuot (C ⊔ D))
    (abc : A ⊔ B ⊔ C = ⊤) (abd : A ⊔ B ⊔ D = ⊤)
    (acd : A ⊔ C ⊔ D = ⊤) (bcd : B ⊔ C ⊔ D = ⊤)
    {w : G} (a : w ∈ A ⊔ lower3 G) (b : w ∈ B ⊔ lower3 G)
    (c : w ∈ C ⊔ lower3 G) (d : w ∈ D ⊔ lower3 G) :
    w ∈ A ⊓ B ⊓ C ⊓ D ⊔ lower3 G := by
  have ft : ∀ L : Subgroup G, FreeQuot (⊤ ⊔ L) := by
    intro L
    rw [top_sup_eq]
    exact FreeQuot.top
  have ab := correct_next fab (ft B) (ft B) (by simp) (by simp) (by simp) (by simpa using a) b
  simp only [inf_top_eq] at ab
  have ab' := correct_next fac fbc (ft C) abc (by simp) (by simp) (by simpa using ab) c
  simp only [inf_top_eq] at ab'
  exact correct_next fad fbd fcd abd acd bcd ab' d

#print axioms lift_reduced
end Xor4
