import Xor4.Collect
import Xor4.Quantum
/-! Perfect quantum strategies from cumulative class-two constraints. -/
namespace Xor4
noncomputable section
open Quantum Quantum.ClassTwo

variable {E A : Type} {Q : Fin 4 → Type} {r : ℕ}

abbrev arity (Q : Fin 4 → Type) [∀ i, Fintype (Q i)] : Fin 4 → ℕ :=
  fun i => Fintype.card (Q i)

def localLetter [Fintype A] (x : A) := letter (Fintype.equivFin A x)

def table [∀ i, Fintype (Q i)] (q : (i : Fin 4) → E → Q i) : E → Columns (arity Q) ℤ :=
  fun e i => localLetter (q i e)

def score (t : E → ZMod r) := FreeGroup.lift fun e => Multiplicative.ofAdd (t e)

def Valid (q : (i : Fin 4) → E → Q i) (t : E → ZMod r) : Prop :=
  ∀ w, classTwoWord q w → score t w = 1

def ValueOne [NeZero r] [Fintype E] (q : (i : Fin 4) → E → Q i) (t : E → ZMod r)
    (p : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (_ : NormedAddCommGroup V)
    (_ : InnerProductSpace ℂ V) (M : Commuting r Q V), M.gameLoss q t p < ε

theorem letter_pullback [Fintype A] (x : FreeGroup A) :
    enc _ (FreeGroup.map (Fintype.equivFin A) x) = 1 ↔ x ∈ lower3 (FreeGroup A) := by
  let e := Fintype.equivFin A
  rw [cell_faithful]
  constructor
  · intro h
    have H : (FreeGroup.map e.symm).comp (FreeGroup.map e) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      simp
    apply lower3_map_le (FreeGroup.map e.symm)
    exact ⟨_,h,DFunLike.congr_fun H x⟩
  · intro h
    exact lower3_map_le (FreeGroup.map e) ⟨_,h,rfl⟩

theorem table_apply [∀ i, Fintype (Q i)] (q : (i : Fin 4) → E → Q i)
    (w : FreeGroup E) (i : Fin 4) :
    (FreeGroup.lift (table q) w) i =
      enc _ (FreeGroup.map (Fintype.equivFin (Q i)) (FreeGroup.map (q i) w)) := by
  induction w using FreeGroup.induction_on with
  | of j => simp [table,localLetter]
  | one => simp
  | inv_of j h => simp only [map_inv,Pi.inv_apply,h]
  | mul x y h e => simp only [map_mul,Pi.mul_apply,h,e]

theorem table_ker [∀ i, Fintype (Q i)] (q : (i : Fin 4) → E → Q i)
    (w : FreeGroup E) :
    w ∈ (FreeGroup.lift (table q)).ker ↔ classTwoWord q w := by
  rw [MonoidHom.mem_ker,funext_iff]
  apply forall_congr'
  intro i
  rw [table_apply]
  exact letter_pullback _

theorem score_sub (t : E → ZMod r) (s : E → ZMod r) :
    score (fun e => t e - s e) = score t / score s := by
  apply FreeGroup.ext_hom
  intro i
  simp [score]

theorem reference_score (q : (i : Fin 4) → E → Q i) (c : ZMod r)
    {w : FreeGroup E} (hw : classTwoWord q w) :
    score (fun _ : E => c) w = 1 := by
  let g := score (fun _ : Q 0 => c)
  have he : score (fun _ : E => c) = g.comp (FreeGroup.map (q 0)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [score,g]
  rw [he,MonoidHom.comp_apply]
  exact MonoidHom.mem_ker.mp (kills_three g (hw 0))

theorem value_one_valid [Fintype E] [Nonempty E] [NeZero r] (q : (i : Fin 4) → E → Q i)
    (t : E → ZMod r) (p : E → ℝ) (hp : ∀ e, 0 < p e) (h : ValueOne q t p) :
    Valid q t :=
  (obstruction q (score t)).mp (free_necessary q t p hp h)

theorem valid_strategy [∀ i, Fintype (Q i)] [Nonempty E] [NeZero r]
    (q : (i : Fin 4) → E → Q i) (t : E → ZMod r) (h : Valid q t) :
    TensorPerfect q t ∧ FiniteProtocol q t := by
  let o : E := Classical.arbitrary E
  apply strategy_of_relations (d := arity Q) q (fun _ x => localLetter x) t o
  intro w hw
  have hc := (table_ker q w).mp hw
  change score (fun e => t e - t o) w = 1
  rw [score_sub t (fun _ => t o),MonoidHom.div_apply,h w hc,reference_score q (t o) hc,div_self']

/-- Dimension finiteness at value one for four explicit-question players. -/
theorem finite_at_one [Fintype E] [Nonempty E] [∀ i, Fintype (Q i)] [NeZero r]
    (q : (i : Fin 4) → E → Q i) (t : E → ZMod r) (p : E → ℝ) (hp : ∀ e, 0 < p e)
    (h : ValueOne q t p) : TensorPerfect q t ∧ FiniteProtocol q t :=
  valid_strategy q t (value_one_valid q t p hp h)


variable [Fintype E] [Nonempty E] [∀ i, Fintype (Q i)] [NeZero r]

theorem value_iff_valid (q : (i : Fin 4) → E → Q i) (t : E → ZMod r)
    (p : E → ℝ) (hp : ∀ e, 0 < p e) : ValueOne q t p ↔ Valid q t :=
  ⟨value_one_valid q t p hp,fun h => tensor_approx q t p (valid_strategy q t h).1⟩

theorem dimension_four (q : (i : Fin 4) → E → Q i) (t : E → ZMod r)
    (p : E → ℝ) (hp : ∀ e, 0 < p e) : ValueOne q t p ↔ TensorPerfect q t :=
  ⟨fun h => (finite_at_one q t p hp h).1, tensor_approx q t p⟩

theorem perfect_iff_valid (q : (i : Fin 4) → E → Q i) (t : E → ZMod r) :
    TensorPerfect q t ↔ Valid q t :=
  (dimension_four q t (fun _ => 1) (fun _ => zero_lt_one)).symm.trans
    (value_iff_valid q t (fun _ => 1) (fun _ => zero_lt_one))

#print axioms finite_at_one
#print axioms dimension_four
#print axioms value_iff_valid
end
end Xor4
