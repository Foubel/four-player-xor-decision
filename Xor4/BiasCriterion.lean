import Xor4.Criterion
import Xor4.Bias

/-! # Critère quantique et biais classique

Le premier résultat est valable pour tout module non nul. Pour les deux
derniers, la parité est binaire. Les lois des tirages peuvent varier.
-/

noncomputable section
namespace Xor4
open Quantum Communication Communication.Varying

variable {E : Type} [Fintype E] [Nonempty E]
    {Q : Player → Type} [∀ i, Fintype (Q i)] {r : ℕ} [NeZero r]

theorem obstruction_of_failure (q : (i : Player) → E → Q i) (t : E → ZMod r)
    (h : ¬TensorPerfect q t) :
    ∃ w : List (E × Bool), (∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1) ∧
      total t w ≠ 0 := by
  by_contra hn
  apply h
  apply (perfect_iff_valid q t).mpr
  apply (obstruction q (score t)).mp
  intro w
  refine Quot.inductionOn w ?_
  intro v hv
  have hw (i) : evaluate (fun e => FreeGroup.of (q i e)) v = 1 := by
    rw [← lift_evaluate]
    simpa only [FreeGroup.map_eq_lift, Function.comp_def, FreeGroup.quot_mk_eq_mk] using hv i
  have he : total t v = 0 := by
    by_contra hb
    exact hn ⟨v,hw,hb⟩
  rw [score, FreeGroup.quot_mk_eq_mk, lift_total, he]
  rfl

/-- Une promesse insoluble ne possède pas même de protocole déterministe
sous-linéaire sur une suite de longueurs non bornée. -/
theorem linear_cost_of_failure (q : (i : Player) → E → Q i) (t : E → ZMod r)
    (h : ¬TensorPerfect q t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (n b : ℕ) (T : Talk Q r n b),
      (∀ x, T.run q x = ∑ i, t (x i)) → κ * n ≤ (b:ℝ) + Real.log r / Real.log 2 := by
  obtain ⟨w,hw,hbad⟩ := obstruction_of_failure q t h
  let δ : ℝ := (Fintype.card E : ℝ)⁻¹
  have hc : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ : 0 < δ := inv_pos.mpr hc
  have hp : Law (fun _ : E => δ) := by
    refine ⟨fun _ => hδ.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  obtain ⟨κ,hκ,hu⟩ := linear_cost q t hw hbad hδ
  exact ⟨κ,hκ,fun n b => hu n b _ (fun _ => hp) (fun _ _ => le_rfl)⟩

/-- Une stratégie parfaite donne une minoration du biais de la parité
valable pour toutes les lois de probabilité indépendantes. -/
theorem binary_bias_positive (q : (i : Player) → E → Q i) (t : E → ZMod 2)
    (h : TensorPerfect q t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (p : Fin n → E → ℝ), (∀ i, Law (p i)) →
      ∃ f : Replies Q n 2, ε ≤ bias q p t f := by
  have hi := (valid_strategy q t ((perfect_iff_valid q t).mp h)).2
  exact positive_bias q t ((interactive_iff_finite q t).mpr hi)

/-- La décroissance exponentielle uniforme pour toutes les familles de lois
à minoration commune équivaut exactement à l'absence de stratégie parfaite. -/
theorem binary_bias_iff (q : (i : Player) → E → Q i) (t : E → ZMod 2) :
    (¬TensorPerfect q t) ↔ ∀ δ : ℝ, 0 < δ → BiasDecays q t δ := by
  constructor
  · intro h δ hδ
    obtain ⟨w,hw,hbad⟩ := obstruction_of_failure q t h
    exact negative_bias q t hw hbad hδ
  · intro hd h
    obtain ⟨ε,hε,hu⟩ := binary_bias_positive q t h
    let δ : ℝ := (Fintype.card E : ℝ)⁻¹
    have hc : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hδ : 0 < δ := inv_pos.mpr hc
    have hp : Law (fun _ : E => δ) := by
      refine ⟨fun _ => hδ.le, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc.ne'
    obtain ⟨k,ρ,_,_,hlt,hb⟩ := hd δ hδ
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < ε^k / (16:ℝ)^k by positivity) hlt
    obtain ⟨f,hf⟩ := hu n _ (fun _ => hp)
    have hsup := hb n _ (fun _ => hp) (fun _ _ => le_rfl) f
    rw [lt_div_iff₀ (by positivity), mul_comm] at hn
    exact (not_lt_of_ge ((pow_le_pow_left₀ hε.le hf k).trans hsup)) hn

#print axioms linear_cost_of_failure
#print axioms binary_bias_positive
#print axioms binary_bias_iff

end Xor4
