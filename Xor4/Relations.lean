import Xor4.Full
/-! Unpointed free words, with arbitrary (possibly repeated) questions and unused letters. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

variable {E A : Type}

theorem three_preimage (q : E → A) {w : FreeGroup E}
    (h : FreeGroup.map q w ∈ lower3 (FreeGroup A)) :
    w ∈ (FreeGroup.map q).ker ⊔ lower3 (FreeGroup E) := by
  classical
  let p := FreeGroup.map q
  let u := fun a => if e : a ∈ Set.range q then FreeGroup.of e.choose else 1
  let s := FreeGroup.lift u
  have eq : p.comp (s.comp p) = p := by
    apply FreeGroup.ext_hom
    intro x
    have e : q x ∈ Set.range q := ⟨x,rfl⟩
    simp only [p,MonoidHom.comp_apply,s,FreeGroup.map.of,FreeGroup.lift_apply_of,
      u,dite_eq_left e,show q e.choose = q x from e.choose_spec]
  let z := s (p w)
  have he : p z = p w := DFunLike.congr_fun eq w
  have hz : z ∈ lower3 (FreeGroup E) := lower3_map_le s ⟨p w,h,rfl⟩
  have hx : w * z⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  exact mem_sup_of_normal_right.mpr ⟨_,hx,_,hz,inv_mul_cancel_right w z⟩

variable {Q : Fin 4 → Type} (q : (i : Fin 4) → E → Q i)

def exactWord (w : FreeGroup E) : Prop := ∀ i, FreeGroup.map (q i) w = 1

def classTwoWord (w : FreeGroup E) : Prop :=
  ∀ i, FreeGroup.map (q i) w ∈ lower3 (FreeGroup (Q i))

variable {V : Type} [CommGroup V]

theorem lift_word [Fintype E] (f : FreeGroup E →* V) {w : FreeGroup E} (hw : classTwoWord q w) :
    ∃ z, exactWord q z ∧ f z = f w := by
  obtain ⟨z,hz,he⟩ := lift_loop f w _
    (Ident.reader (q 0)) (Ident.reader (q 1)) (Ident.reader (q 2)) (Ident.reader (q 3))
    (three_preimage _ (hw 0)) (three_preimage _ (hw 1))
    (three_preimage _ (hw 2)) (three_preimage _ (hw 3)) rfl
  refine ⟨z,?_,he⟩
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact hz.1.1.1
  · exact hz.1.1.2
  · exact hz.1.2
  · exact hz.2

open scoped Classical in
noncomputable def exponents (E : Type) :=
  FreeGroup.lift (fun e : E => Multiplicative.ofAdd (fun x : E => if x = e then (1:ℤ) else 0))

/-- All signed multiplicities are preserved simultaneously. -/
theorem integral_lifting [Fintype E] {w : FreeGroup E} (hw : classTwoWord q w) :
    ∃ z, exactWord q z ∧ exponents E z = exponents E w :=
  lift_word q _ hw

theorem obstruction [Fintype E] (f : FreeGroup E →* V) :
    (∀ w, exactWord q w → f w = 1) ↔ (∀ w, classTwoWord q w → f w = 1) := by
  constructor
  · intro h w hw
    obtain ⟨z,hz,he⟩ := lift_word q f hw
    exact he.symm.trans (h z hz)
  · intro h w hw
    apply h
    intro i
    rw [hw i]
    exact one_mem _

#print axioms integral_lifting
#print axioms obstruction
end Xor4
