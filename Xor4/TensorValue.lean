import Xor4.Main

/-! # Supremum sur les stratégies tensorielles de dimension finie

La dimension locale varie arbitrairement avec la stratégie. Pour toute
stratégie, même imparfaite, le plongement dans le modèle commutant
préserve les probabilités de toutes les issues.
-/

noncomputable section
namespace Xor4
open Quantum Matrix
open scoped BigOperators Matrix

namespace Quantum.Projections

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype I] [DecidableEq I] {P : I → Module.End ℂ V}

/-- L'usage des endomorphismes linéaires algébriques ne permet aucun
projecteur non borné. La norme opératorielle est au plus un. -/
theorem contraction (h : Projections P) (i : I) (x : V) : ‖P i x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← h.total_mass x]
  exact Finset.single_le_sum (f := fun j => ‖P j x‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem is_continuous (h : Projections P) (i : I) : Continuous (P i) := by
  let T := (P i).mkContinuous 1 (fun x => by rw [one_mul]; exact h.contraction i x)
  exact T.continuous

end Quantum.Projections

variable {E : Type} [Fintype E] {Q : Player → Type} {r : ℕ} [NeZero r]

def allAnswers (r : ℕ) : Answers r ≃ (Player → ZMod r) where
  toFun := answers
  invFun z := ((z 0, z 1), (z 2, z 3))
  left_inv _ := rfl
  right_inv z := by
    funext i
    fin_cases i <;> rfl


/-- Le vecteur, les quatre familles de mesures et leurs relations. -/
structure TensorStrategy (r : ℕ) [NeZero r] (Q : Player → Type) where
  I : Player → Type
  finite : ∀ i, Fintype (I i)
  dec : ∀ i, DecidableEq (I i)
  v : ((i : Player) → I i) → ℂ
  P : (i : Player) → Q i → ZMod r → Matrix (I i) (I i) ℂ
  norm : letI := finite; mass v = 1
  pvm : letI := finite; letI := dec; ∀ i x, IsPVM (P i x)

attribute [local instance] TensorStrategy.finite TensorStrategy.dec

namespace TensorStrategy

variable (S : TensorStrategy r Q) (q : (i : Player) → E → Q i) (t : E → ZMod r) (p : E → ℝ)

def amplitude (e : E) (z : Answers r) : ((i : Player) → S.I i) → ℂ :=
  tensor (fun i => S.P i (q i e) (answers z i)) *ᵥ S.v

def success : ℝ :=
  ∑ e, p e * ∑ z : Answers r, if answerTotal z = t e then mass (S.amplitude q e z) else 0

def commuting : Commuting r Q (EuclideanSpace ℂ ((i : Player) → S.I i)) where
  v := WithLp.toLp 2 S.v
  norm := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    exact S.norm
  P := fun i x z => op (promote S.I i (S.P i x z))
  pvm := fun i x => promote_pvm i (S.pvm i x)
  cross := fun _ _ hij _ _ _ _ => op_commute hij _ _

omit [Fintype E] in
theorem amplitudes (e : E) (z : Answers r) :
    S.commuting.clause q e z S.commuting.v = WithLp.toLp 2 (S.amplitude q e z) := by
  let B := fun i : Player => S.P i (q i e) (answers z i)
  have he : S.commuting.clause q e z = op (tensor B) := by
    change ((op (promote S.I 0 (B 0)) * op (promote S.I 1 (B 1))) *
      (op (promote S.I 2 (B 2)) * op (promote S.I 3 (B 3)))) = _
    rw [← op_mul, ← op_mul, ← op_mul, promote_all]
  rw [he, op_apply]
  rfl

omit [Fintype E] in
theorem probabilities (e : E) (z : Answers r) :
    ‖S.commuting.clause q e z S.commuting.v‖ ^ 2 = mass (S.amplitude q e z) := by
  rw [amplitudes, EuclideanSpace.norm_sq_eq]
  rfl

/-- Même somme de Born écrite avec les sorties comme familles indexées par joueur. -/
theorem success_expanded :
    S.success q t p =
      ∑ e, p e * ∑ z : Player → ZMod r,
        if (∑ i, z i) = t e then
          mass (tensor (fun i => S.P i (q i e) (z i)) *ᵥ S.v) else 0 := by
  refine Fintype.sum_congr _ _ fun e => congrArg (p e * ·) ?_
  refine Fintype.sum_equiv (allAnswers r) _ _ fun z => ?_
  simp only [show allAnswers r z = answers z from rfl, answers_total, amplitude]

theorem win_eq : win q t p S.commuting = S.success q t p := by
  simp only [win, success, probabilities]

end TensorStrategy

variable (q : (i : Player) → E → Q i) (t : E → ZMod r) (p : E → ℝ)

def tensorOutcomes : Set ℝ := {x | ∃ S : TensorStrategy r Q, S.success q t p = x}

def tensorValue := sSup (tensorOutcomes q t p)

theorem tensor_subset : tensorOutcomes q t p ⊆ outcomes q t p := by
  rintro _ ⟨S, rfl⟩
  exact ⟨_,_,_,inferInstance,S.commuting,S.win_eq q t p⟩

/-- Une stratégie parfaite donne une probabilité de succès un atteinte. -/
theorem tensor_attained (ht : ∑ e, p e = 1) (h : TensorPerfect q t) :
    1 ∈ tensorOutcomes q t p := by
  obtain ⟨J, finite, dec, v, P, hv, hP, hwin⟩ := h
  let S : TensorStrategy r Q := ⟨J, finite, dec, v, P, hv, hP⟩
  have he : S.commuting.gameLoss q t p = 0 := by
    unfold Commuting.gameLoss Commuting.loss losingMass
    apply Finset.sum_eq_zero
    intro e _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro z _
    split
    · rfl
    · rename_i hz
      have hh : S.amplitude q e z = 0 := hwin e (answers z) (by rwa [answers_total])
      rw [S.probabilities, hh]
      simp [mass]
  refine ⟨S, ?_⟩
  rw [← S.win_eq]
  simpa only [he, add_zero] using win_loss q t p S.commuting ht

/-- Les réponses constantes fournissent une stratégie dans chaque jeu. -/
theorem tensor_nonempty : (tensorOutcomes q t p).Nonempty := by
  let S : TensorStrategy r Q :=
    { I := fun _ => Unit
      finite := fun _ => inferInstance
      dec := fun _ => inferInstance
      v := fun _ => 1
      P := fun _ _ z => project (1 : Matrix Unit Unit ℂ) (fun _ => 0) z
      norm := by simp [mass]
      pvm := fun _ _ => project_pvm (by exact one_mem _) _ }
  exact ⟨S.success q t p, S, rfl⟩

theorem tensor_le_commuting (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    tensorValue q t p ≤ commutingValue q t p :=
  csSup_le_csSup ⟨1,upper q t p hp ht⟩ (tensor_nonempty q t p) (tensor_subset q t p)

variable [Nonempty E] [∀ i, Fintype (Q i)]

/-- Le supremum tensoriel vaut un si et seulement si une stratégie finie
parfaite existe. -/
theorem tensor_supremum (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    tensorValue q t p = 1 ↔ TensorPerfect q t := by
  have hu := upper q t p hp ht
  have hu' : ∀ x ∈ tensorOutcomes q t p, x ≤ 1 :=
    fun x hx => hu x (tensor_subset q t p hx)
  constructor
  · intro h
    apply (finite_dimension q t p hp ht).mp
    apply le_antisymm (Real.sSup_le hu zero_le_one)
    rw [← h]
    exact tensor_le_commuting q t p hp ht
  · intro h
    exact le_antisymm (Real.sSup_le hu' zero_le_one)
      (le_csSup ⟨1,hu'⟩ (tensor_attained q t p ht h))

#print axioms Quantum.Projections.is_continuous
#print axioms TensorStrategy.probabilities
#print axioms TensorStrategy.success_expanded
#print axioms tensor_le_commuting
#print axioms tensor_subset
#print axioms tensor_attained
#print axioms tensor_supremum

end Xor4
