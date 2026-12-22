import Xor4.Abelian
/-! Class-two collection in integral triangular coordinates. No division in a lattice. -/
namespace Xor4
noncomputable section
open Subgroup
open Quantum.ClassTwo
open scoped commutatorElement

variable {d : ℕ}

def letter (i : Fin d) : Cell d ℤ := ⟨fun j => if j = i then 1 else 0,0⟩
def enc (d : ℕ) := FreeGroup.lift (@letter d)

@[simp] theorem enc_of (i : Fin d) : enc d (FreeGroup.of i) = letter i := by simp [enc]
theorem enc_counts (x : FreeGroup (Fin d)) : (enc d x).a = counts x := by
  induction x using FreeGroup.induction_on with
  | one => ext; simp
  | of i => ext; simp [letter]
  | inv_of i h =>
    funext j
    rw [map_inv,Cell.a_inv,h,counts_inv,Pi.neg_apply]
  | mul x y h e =>
    funext j
    rw [map_mul,Cell.a_mul,h,e,counts_mul,Pi.add_apply]

theorem cell_bracket (x y : Cell d ℤ) (k : Pair d) :
    (⁅x,y⁆).c k = x.a k.val.1*y.a k.val.2-y.a k.val.1*x.a k.val.2 := by
  simp only [commutatorElement_def,Cell.c_mul,Cell.a_mul,Cell.a_inv,Cell.c_inv]
  ring

theorem cell_bracket_a (x y : Cell d ℤ) : (⁅x,y⁆).a = 0 := by
  funext k
  simp only [commutatorElement_def,Cell.a_mul,Cell.a_inv,Pi.zero_apply]
  ring

theorem cell_center {x : Cell d ℤ} (h : x.a = 0) : x ∈ center (Cell d ℤ) := by
  rw [mem_center_iff]
  intro y
  apply Cell.ext <;> funext i <;> simp [h,add_comm]

theorem cell_class_two (d : ℕ) : lower3 (Cell d ℤ) = ⊥ := by
  have h : ⁅(⊤ : Subgroup (Cell d ℤ)),⊤⁆ ≤ center (Cell d ℤ) := by
    exact commutator_le.mpr fun x _ y _ => cell_center (cell_bracket_a x y)
  exact commutator_top_left_eq_bot_iff_le_center.mpr h

theorem letter_bracket (k j : Pair d) :
    (⁅letter k.val.1,letter k.val.2⁆).c j = if j = k then 1 else 0 := by
  rw [cell_bracket]
  have nj : ¬ (j.val.2 = k.val.1 ∧ j.val.1 = k.val.2) := by
    have hj := j.property
    have hk := k.property
    omega
  have hj : j = k ↔ j.val.1 = k.val.1 ∧ j.val.2 = k.val.2 :=
    Subtype.ext_iff.trans Prod.ext_iff
  simp [letter,mul_ite,← ite_and,nj,hj]
  simp only [and_comm]

variable {G : Type} [Group G] (f : FreeGroup (Fin d) →* G)
    (hc : ∀ i j, ⁅f (FreeGroup.of i),f (FreeGroup.of j)⁆ ∈ center G)

def brackets (hc : ∀ i j, ⁅f (FreeGroup.of i),f (FreeGroup.of j)⁆ ∈ center G)
    (k : Pair d) : center G :=
  ⟨_,hc k.val.1 k.val.2⟩

def expand (hc : ∀ i j, ⁅f (FreeGroup.of i),f (FreeGroup.of j)⁆ ∈ center G)
    (a : Pair d → ℤ) : center G :=
  ∏ k, brackets f hc k ^ (a k)

theorem expand_add (a b : Pair d → ℤ) : expand f hc (a+b) = expand f hc a * expand f hc b := by
  simp only [expand,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem expand_neg (a : Pair d → ℤ) : expand f hc (-a) = (expand f hc a)⁻¹ := by
  simp only [expand,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

abbrev basic (i j : Fin d) := ⁅FreeGroup.of i, FreeGroup.of j⁆

theorem expand_ordered (k : Pair d) :
    f (basic k.val.1 k.val.2) = ↑(expand f hc (enc d (basic k.val.1 k.val.2)).c) := by
  rw [show (enc d (basic k.val.1 k.val.2)).c = (fun j => if j = k then 1 else 0) by
        funext j; rw [basic,map_commutatorElement,enc_of,enc_of,letter_bracket]]
  simp [expand,apply_ite,brackets,basic,map_commutatorElement]

theorem enc_inv {x : FreeGroup (Fin d)} (h : counts x = 0) :
    (enc d x⁻¹).c = -(enc d x).c := by
  funext k
  simp [enc_counts,h]

theorem enc_mul {x y : FreeGroup (Fin d)} (h : counts x = 0) :
    (enc d (x*y)).c = (enc d x).c + (enc d y).c := by
  funext k
  simp [enc_counts,h]

theorem counts_comm {E : Type} (x y : FreeGroup E) : counts ⁅x,y⁆ = 0 := by
  simp only [commutatorElement_def,counts_mul,counts_inv]
  rw [add_comm (counts x),add_neg_cancel_right,add_neg_cancel]

theorem expand_basic (i j : Fin d) :
    f (basic i j) = ↑(expand f hc (enc d (basic i j)).c) := by
  rcases lt_trichotomy i j with h|h|h
  · exact expand_ordered f hc ⟨(i,j),h⟩
  · subst j
    simp [basic,expand]
  · have e := expand_ordered f hc ⟨(j,i),h⟩
    change f (basic j i) = ↑(expand f hc (enc d (basic j i)).c) at e
    rw [show basic i j = (basic j i)⁻¹ from (commutatorElement_inv _ _).symm,
      map_inv,enc_inv (counts_comm _ _),expand_neg,e,Subgroup.coe_inv]


/-- The assertion of collection on the kernel of the exponent map is itself a
normal subgroup. This avoids choosing a polycyclic normal form for the ambient group. -/
def collected (hc : ∀ i j, ⁅f (FreeGroup.of i),f (FreeGroup.of j)⁆ ∈ center G) :
    Subgroup (FreeGroup (Fin d)) where
  carrier := {x | counts x = 0 ∧ f x = ↑(expand f hc (enc d x).c)}
  one_mem' := by simp [expand]
  inv_mem' := by
    rintro x ⟨h,e⟩
    exact ⟨by rw [counts_inv,h,neg_zero],by rw [map_inv,e,enc_inv h,expand_neg,Subgroup.coe_inv]⟩
  mul_mem' := by
    rintro x y ⟨h,e⟩ ⟨h',e'⟩
    exact ⟨by rw [counts_mul,h,h',zero_add],by rw [map_mul,e,e',enc_mul h,expand_add,Subgroup.coe_mul]⟩

theorem conj_center {V : Type} [Group V] {x : V} (h : x ∈ center V) (y : V) :
    y * x * y⁻¹ = x := by rw [mem_center_iff.mp h y,mul_inv_cancel_right]

instance (hc : ∀ i j, ⁅f (FreeGroup.of i),f (FreeGroup.of j)⁆ ∈ center G) :
    (collected f hc).Normal where
  conj_mem := by
    rintro x ⟨h,e⟩ y
    have h₁ : enc d x ∈ center (Cell d ℤ) := cell_center ((enc_counts x).trans h)
    have h₂ : f x ∈ center G := by rw [e]; exact Subtype.property _
    refine ⟨by rw [counts_mul,counts_mul,counts_inv,h,add_zero,add_neg_cancel],?_⟩
    rw [map_mul,map_mul,map_inv,conj_center h₂,map_mul,map_mul,map_inv,conj_center h₁]
    exact e

theorem collection {w : FreeGroup (Fin d)} (hw : counts w = 0) :
    f w = ↑(expand f hc (enc d w).c) :=
  (show w ∈ collected f hc from normal_contains (collected f hc)
    (fun i j => ⟨counts_comm _ _,expand_basic f hc i j⟩) hw).2

theorem cell_faithful (w : FreeGroup (Fin d)) :
    enc d w = 1 ↔ w ∈ lower3 (FreeGroup (Fin d)) := by
  constructor
  · intro h
    let N := lower3 (FreeGroup (Fin d))
    let q := QuotientGroup.mk' N
    have hz : ∀ i j, ⁅q (FreeGroup.of i),q (FreeGroup.of j)⁆ ∈ center (FreeGroup (Fin d) ⧸ N) := by
      intro i j
      rw [mem_center_iff]
      intro x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
      change q y * _ = _ * q y
      rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement,← map_commutatorElement]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact commutator_mem_commutator (mem_top _) (commutator_mem_commutator (mem_top _) (mem_top _))
    apply (QuotientGroup.eq_one_iff _).mp
    have h0 : counts w = 0 := by rw [← enc_counts,h]; rfl
    change q w = 1
    rw [collection q hz h0,h]
    simp [expand]
  · intro h
    have hx : enc d w ∈ lower3 (Cell d ℤ) := lower3_map_le (enc d) ⟨w,h,rfl⟩
    rw [cell_class_two] at hx
    exact hx

#print axioms cell_faithful
end
end Xor4
