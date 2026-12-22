import Xor4.Lifting
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
/-! Partitions of pointed sets generate normal subgroups of a free group.
We use the right quotient of two letters. The extra vertex is the identity. -/
namespace Xor4
open Subgroup
variable {ι α : Type}

def vertex : Option ι → FreeGroup ι
  | none => 1
  | some i => FreeGroup.of i

def edge (i j : Option ι) := vertex i * (vertex j)⁻¹

/-- All relations follow normally from identifications of marked vertices. -/
def Ident (A : Subgroup (FreeGroup ι)) : Prop :=
  ∀ (N : Subgroup (FreeGroup ι)) [N.Normal],
    (∀ i j, edge i j ∈ A → edge i j ∈ N) → A ≤ N

variable {A B : Subgroup (FreeGroup ι)}

theorem Ident.join (ha : Ident A) (hb : Ident B) : Ident (A ⊔ B) := by
  intro N _ h
  exact sup_le (ha N (fun i j he => h i j ((le_sup_left : A ≤ A ⊔ B) he)))
    (hb N (fun i j he => h i j ((le_sup_right : B ≤ A ⊔ B) he)))

theorem Ident.bot : Ident (⊥ : Subgroup (FreeGroup ι)) := fun _ _ _ => bot_le

theorem Ident.single (i j : Option ι) : Ident (normalClosure {edge i j}) := by
  intro N _ h
  apply normalClosure_le_normal
  rintro x (rfl : x = edge i j)
  exact h i j (subset_normalClosure (Set.mem_singleton _))

theorem edge_mem [A.Normal] (i j : Option ι) :
    edge i j ∈ A ↔ QuotientGroup.mk' A (vertex i) = QuotientGroup.mk' A (vertex j) := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' A (vertex i * (vertex j)⁻¹) = 1 ↔ _
  rw [map_mul,map_inv,mul_inv_eq_one]

theorem Ident.reader (f : ι → α) : Ident (FreeGroup.map f).ker := by
  classical
  intro N _ h
  let q := QuotientGroup.mk' N
  let u := fun a => if e : a ∈ Set.range f then q (FreeGroup.of e.choose) else 1
  have E : (FreeGroup.lift u).comp (FreeGroup.map f) = q := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, FreeGroup.map.of,FreeGroup.lift_apply_of]
    have e : f x ∈ Set.range f := ⟨x,rfl⟩
    change (if e : f x ∈ Set.range f then q (FreeGroup.of e.choose) else 1) = _
    rw [dite_eq_left e]
    apply (edge_mem (A := N) (some e.choose) (some x)).mp
    apply h
    rw [MonoidHom.mem_ker,edge,vertex,vertex,map_mul,map_inv,FreeGroup.map.of,
      FreeGroup.map.of,show f e.choose = f x from e.choose_spec,mul_inv_cancel]
  intro w hw
  apply (QuotientGroup.eq_one_iff _).mp
  change q w = 1
  rw [← E, MonoidHom.comp_apply,MonoidHom.mem_ker.mp hw,map_one]

theorem Ident.free [Finite ι] [A.Normal] (ha : Ident A) : FreeQuot A := by
  classical
  let q := QuotientGroup.mk' A
  let T := {a : FreeGroup ι ⧸ A | a ∈ Set.range (q ∘ vertex) ∧ a ≠ 1}
  let : Fintype T := ((Set.finite_range (q ∘ vertex)).sep (· ≠ 1)).fintype
  let tag : (FreeGroup ι ⧸ A) → FreeGroup T :=
    fun a => if h : a ∈ T then FreeGroup.of ⟨a,h⟩ else 1
  let p := FreeGroup.lift (fun i => tag (q (FreeGroup.of i)))
  have V (i : Option ι) : p (vertex i) = tag (q (vertex i)) := by
    cases i with
    | none => simp [vertex,tag,T]
    | some i => simp [vertex,p]
  refine ⟨T,inferInstance,p,?_,?_⟩
  · have R : ∀ a : T, FreeGroup.of a ∈ p.range := by
      rintro ⟨a,hr,hn⟩
      have ha' : a ∈ T := ⟨hr,hn⟩
      obtain ⟨i,hi⟩ := hr
      refine ⟨vertex i,?_⟩
      rw [V,show q (vertex i) = a from hi]
      exact dite_eq_left ha'
    intro x
    change x ∈ p.range
    induction x using FreeGroup.induction_on with
    | of a => exact R a
    | one => exact p.range.one_mem
    | inv_of a h => exact p.range.inv_mem h
    | mul x y h e => exact p.range.mul_mem h e
  · apply le_antisymm
    · have E : (FreeGroup.lift (Subtype.val : T → _)).comp p = q := by
        apply FreeGroup.ext_hom
        intro i
        rw [MonoidHom.comp_apply,show p (FreeGroup.of i) = _ from V (some i)]
        by_cases e : q (vertex (some i)) = 1
        · rw [e]
          simpa [tag,T,vertex] using e.symm
        · have e' : q (vertex (some i)) ∈ T := ⟨⟨some i,rfl⟩,e⟩
          simp only [tag,dite_eq_left e',FreeGroup.lift_apply_of]
          rfl
      intro w hw
      apply (QuotientGroup.eq_one_iff _).mp
      change q w = 1
      rw [← E,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hw,map_one]
    · apply ha
      intro i j h
      rw [MonoidHom.mem_ker,edge,map_mul,map_inv,V,V,
        show q (vertex i) = q (vertex j) from (edge_mem i j).mp h,mul_inv_cancel]

end Xor4
