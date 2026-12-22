import Xor4.Point
import Xor4.Main
/-! Explicit bounds for the size of the finite quotient. -/
noncomputable section
namespace Xor4.Point
open Quantum Quantum.ClassTwo

variable {n : ℕ} {Q : Fin 4 → Type} {r : ℕ}
theorem trim_range {G : Type} [Group G] (g : Fin (n+1) → G) (hg : g (Fin.last n) = 1) :
    (FreeGroup.lift g).range = (FreeGroup.lift (fun j : Fin n => g j.castSucc)).range := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    induction w using FreeGroup.induction_on with
    | one => exact ⟨1,by simp⟩
    | of j =>
      rw [FreeGroup.lift_apply_of]
      induction j using Fin.lastCases with
      | last => rw [hg]; exact Subgroup.one_mem _
      | cast j => exact ⟨FreeGroup.of j,FreeGroup.lift_apply_of⟩
    | inv_of j h => rw [map_inv]; exact Subgroup.inv_mem _ h
    | mul x y h e => rw [map_mul]; exact Subgroup.mul_mem _ h e
  · rintro _ ⟨w,rfl⟩
    induction w using FreeGroup.induction_on with
    | one => exact ⟨1,by simp⟩
    | of j =>
      rw [FreeGroup.lift_apply_of]
      exact ⟨FreeGroup.of j.castSucc, FreeGroup.lift_apply_of⟩
    | inv_of j h => rw [map_inv]; exact Subgroup.inv_mem _ h
    | mul x y h e => rw [map_mul]; exact Subgroup.mul_mem _ h e

variable (q : (i : Player) → Fin (n+1) → Q i)

def volume (n : ℕ) := (n+1).choose 2

theorem clear_point :
    ∃ s u : ℕ, 0 < s ∧ 0 < u ∧ s * u ≤ 2 ^ volume n ∧
      Clears (firstImage (FreeGroup.lift (columns q)).range) s ∧
      Clears (centralImage (FreeGroup.lift (columns q)).range) u := by
  simp only [trim_range (columns q) (columns_last q)]
  exact sparse_bounds (fun e : Fin n => columns q e.castSucc) (fun e => isPoint q e.castSucc)

variable [NeZero r]

def Model (t : Fin (n+1) → ZMod r) (m : ℕ) : Prop :=
  ∃ (H : Subgroup (Columns (fun _ => n) (ZMod m))) (χ : H →* Circle)
    (hm : ∀ e, ClassTwo.reduce _ m (columns q e) ∈ H),
    ∀ e, χ ⟨ClassTwo.reduce _ m (columns q e), hm e⟩ = ZMod.toCircle (t e - t (Fin.last n))


theorem of_character (t : Fin (n+1) → ZMod r) (m : ℕ)
    (η : (FreeGroup.lift (columns q)).range →* Circle)
    (he : ∀ e, η ((FreeGroup.lift (columns q)).rangeRestrict (FreeGroup.of e)) =
      ZMod.toCircle (t e - t (Fin.last n)))
    (h : ∃ χ : (FreeGroup.lift (columns q)).range.map (ClassTwo.reduce _ m) →* Circle,
      ∀ x, χ ((ClassTwo.reduce _ m).subgroupMap (FreeGroup.lift (columns q)).range x) = η x) :
    Model q t m := by
  obtain ⟨χ,hχ⟩ := h
  let d := fun _ : Player => n
  let ρ := FreeGroup.lift (columns q)
  let H := ρ.range.map (ClassTwo.reduce d m)
  let x := fun e => ρ.rangeRestrict (FreeGroup.of e)
  have hx (e) : (x e).val = columns q e := FreeGroup.lift_apply_of
  have hg (e) : ClassTwo.reduce d m (columns q e) ∈ H :=
    ⟨(x e).val, (x e).property, by rw [hx]⟩
  refine ⟨H,χ,hg,fun e => ?_⟩
  have hs : (⟨ClassTwo.reduce d m (columns q e), hg e⟩ : H) =
      (ClassTwo.reduce d m).subgroupMap ρ.range (x e) := by
    apply Subtype.ext
    exact congrArg (ClassTwo.reduce d m) (hx e).symm
  rw [hs, hχ]
  exact he e

theorem small_model (t : Fin (n+1) → ZMod r) (ht : Valid q t) :
    ∃ m : ℕ, 0 < m ∧ m ≤ r * 2 ^ volume n ∧ Model q t m := by
  obtain ⟨s,u,hs,hu,hc,ha,hb⟩ := clear_point q
  obtain ⟨η,he,hη⟩ := character_of_relations (columns q) (fun e => t e - t (Fin.last n))
    (pointed_relations q t ht)
  have hr := NeZero.pos r
  refine ⟨r*u*s,Nat.mul_pos (Nat.mul_pos hr hu) hs,?_,of_character q t _ η he ?_⟩
  · rw [mul_assoc,mul_comm u]
    exact Nat.mul_le_mul_left _ hc
  exact reduced_character (columns q) (fun e i => (isPoint q e i).simple) hr hs hu ha hb η hη

theorem binary_model (t : Fin (n+1) → ZMod 2) (ht : Valid q t) :
    Model q t (2^(1+volume n)) := by
  obtain ⟨s,u,hs,hu,hc,ha,hb⟩ := clear_point q
  obtain ⟨η,he,hη⟩ := character_of_relations (columns q) (fun e => t e - t (Fin.last n))
    (pointed_relations q t ht)
  exact of_character q t _ η he (reduced_binary_character (columns q)
    (fun e i => (isPoint q e i).simple) hs hu ha hb hc η hη)

#print axioms small_model
#print axioms binary_model
end Xor4.Point
