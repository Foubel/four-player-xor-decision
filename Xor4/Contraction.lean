import Xor4.Partitions
/-! Remove disconnected triples by contractible identifications of marked points. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

variable {ι : Type} {A B C D M : Subgroup (FreeGroup ι)}

theorem all_if_vertices {M : Subgroup (FreeGroup ι)}
    (h : ∀ i, vertex i ∈ M) : M = ⊤ := by
  apply top_unique
  intro x hx0
  clear hx0
  induction x using FreeGroup.induction_on with
  | one => exact M.one_mem
  | of i => exact h (some i)
  | inv_of i ih => exact M.inv_mem ih
  | mul x y hx hy => exact M.mul_mem hx hy

theorem separating [M.Normal] (hm : M ≠ ⊤) (hd : Ident D) :
    ∃ i j : Option ι, vertex i ∉ M ∧ edge i j ∉ M ∧ (D ≤ M ∨ edge i j ∈ D) := by
  by_cases h : D ≤ M
  · have H : ¬ ∀ i, vertex i ∈ M := fun e => hm (all_if_vertices e)
    obtain ⟨i,hi⟩ := not_forall.mp H
    exact ⟨i,none,hi,by simpa [edge,vertex] using hi,Or.inl h⟩
  · have H : ¬ ∀ i j, edge i j ∈ D → edge i j ∈ M := fun e => h (hd M e)
    push Not at H
    obtain ⟨i,j,e,f⟩ := H
    by_cases g : vertex i ∈ M
    · have h' : vertex j ∉ M := fun z => f (M.mul_mem g (M.inv_mem z))
      have inv : edge j i = (edge i j)⁻¹ := by simp [edge]
      exact ⟨j,i,h',by rw [inv,Subgroup.inv_mem_iff]; exact f,Or.inr (by rw [inv]; exact D.inv_mem e)⟩
    exact ⟨i,j,g,f,Or.inr e⟩

theorem kills_three {G V : Type} [Group G] [CommGroup V] (f : G →* V) :
    lower3 G ≤ f.ker := by
  apply commutator_le.mpr
  intro x _ y _
  rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
  rw [mul_comm (f x),mul_inv_cancel_right,mul_inv_cancel]

theorem contraction [M.Normal] (hm : Ident M)
    {i j : Option ι} (hi : vertex i ∉ M) (hij : edge i j ∉ M) :
    ∃ s : FreeGroup ι →* FreeGroup ι,
    (∀ R : Subgroup (FreeGroup ι), ∀ [R.Normal], Ident R → (R ≤ M ∨ edge i j ∈ R) →
       R ⊔ normalClosure {edge i j} ≤ R.comap s) ∧
    (∀ (V : Type) [CommGroup V] (f : FreeGroup ι →* V) (w : FreeGroup ι),
       w ∈ M ⊔ lower3 (FreeGroup ι) → f (s w) = f w) ∧
    (∀ k l, edge k l ∈ M → s (edge k l) = edge k l) ∧
    (∀ R : Subgroup (FreeGroup ι), ∀ [R.Normal], edge i j ∈ R →
      (QuotientGroup.mk' R).comp s = QuotientGroup.mk' R) := by
  classical
  let q := QuotientGroup.mk' M
  let t := (vertex i)⁻¹ * vertex j
  let act := fun x => if q x = q (vertex i) then x * t else x
  let s := FreeGroup.lift (fun k : ι => act (FreeGroup.of k))
  have hs (k : Option ι) : s (vertex k) = act (vertex k) := by
    cases k with
    | some k => simp [vertex,s]
    | none =>
      have h : q (vertex i) ≠ 1 := fun e => hi ((QuotientGroup.eq_one_iff _).mp e)
      change s 1 = act 1
      simp [act, Ne.symm h]
  have nj : q (vertex j) ≠ q (vertex i) := fun e => hij ((edge_mem i j).mpr e.symm)
  have st : s (edge i j) = 1 := by
    rw [edge,map_mul,map_inv,hs,hs]
    simp [act,nj,t]
  have fix (k l : Option ι) (h : edge k l ∈ M) : s (edge k l) = edge k l := by
    have e : q (vertex k) = q (vertex l) := (edge_mem k l).mp h
    rw [edge,map_mul,map_inv,hs,hs]
    simp only [act,e]
    split <;> simp
  have agree : ∀ R : Subgroup (FreeGroup ι), ∀ [R.Normal], edge i j ∈ R →
      (QuotientGroup.mk' R).comp s = QuotientGroup.mk' R := by
    intro R _ h
    let p := QuotientGroup.mk' R
    have ep : p (vertex i) = p (vertex j) := (edge_mem _ _).mp h
    have z : p t = 1 := by simp [t,ep]
    change p.comp s = p
    apply FreeGroup.ext_hom
    intro k
    simp only [MonoidHom.comp_apply,s,FreeGroup.lift_apply_of,act]
    split <;> simp [z]
  refine ⟨s,?_,?_,fix,agree⟩
  · intro R _ hr c
    apply sup_le
    · rcases c with h|h
      · apply hr
        intro k l e
        change s _ ∈ R
        rwa [fix k l (h e)]
      · let p := QuotientGroup.mk' R
        have eq : p.comp s = p := agree R h
        intro x hx
        change s x ∈ R
        apply (QuotientGroup.eq_one_iff _).mp
        change p.comp s x = 1
        rw [eq]
        exact (QuotientGroup.eq_one_iff _).mpr hx
    · apply normalClosure_le_normal
      rintro x (rfl : x = edge i j)
      change s _ ∈ R
      rw [st]
      exact R.one_mem
  · intro V _ f w hw
    let a := f.comp s / f
    have h : M ≤ a.ker := by
      apply hm
      intro k l e
      rw [MonoidHom.mem_ker,show a (edge k l) = _ from MonoidHom.div_apply (f.comp s) f _,
          MonoidHom.comp_apply,fix k l e,div_self']
    have hv : a w = 1 := MonoidHom.mem_ker.mp ((sup_le h (kills_three a)) hw)
    exact div_eq_one.mp hv

end Xor4
