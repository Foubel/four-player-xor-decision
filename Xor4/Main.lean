import Xor4.Decide
import Xor4.Original
import Xor4.Communication
/-! Final statements. The game has exactly four players, one question per player.
The commuting value below is the supremum of Born winning probabilities on
complex Hilbert spaces, with one family of projections per local question.
All weights are strictly positive. A repeated row is a separate element of E. -/
namespace Xor4
noncomputable section
open Quantum Communication

variable {E : Type} {Q : Fin 4 → Type} {r : ℕ}

def latticeTwo (q : (i : Fin 4) → E → Q i) : Set (E → ℤ) :=
  {u | ∃ w, classTwoWord q w ∧ counts w = u}

def latticeExact (q : (i : Fin 4) → E → Q i) : Set (E → ℤ) :=
  {u | ∃ w, exactWord q w ∧ counts w = u}

theorem four_lattices [Fintype E] (q : (i : Fin 4) → E → Q i) :
    latticeExact q = latticeTwo q := by
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w,fun i => ?_,rfl⟩
    rw [hw i]
    exact Subgroup.one_mem _
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,hz,he⟩ := integral_lifting q hw
    exact ⟨z,hz,congrArg Multiplicative.toAdd he⟩

variable [Fintype E] (q : (i : Fin 4) → E → Q i) (t : E → ZMod r) (p : E → ℝ)

def LatticeTest : Prop := ∀ u ∈ latticeTwo q, ∑ e, u e • t e = 0

theorem valid_lattice : Valid q t ↔ LatticeTest q t := by
  have E' (w : FreeGroup E) : score t w = 1 ↔ ∑ e, counts w e • t e = 0 := by
    rw [abelian_formula (score t) w]
    simp only [score,FreeGroup.lift_apply_of]
    rfl
  constructor
  · rintro h _ ⟨w,hw,rfl⟩
    exact (E' w).mp (h w hw)
  · exact fun h w hw => (E' w).mpr (h _ ⟨w,hw,rfl⟩)

variable [NeZero r]

def win {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : Commuting r Q V) :=
  ∑ e, p e * ∑ z : Answers r, if answerTotal z = t e then ‖M.clause q e z M.v‖ ^ 2 else 0

def outcomes : Set ℝ :=
  {x | ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Commuting r Q V), win q t p M = x}

def commutingValue := sSup (outcomes q t p)

theorem win_loss {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : Commuting r Q V) (ht : ∑ e, p e = 1) :
    win q t p M + M.gameLoss q t p = 1 := by
  rw [win,Commuting.gameLoss,← Finset.sum_add_distrib,← ht]
  apply Finset.sum_congr rfl
  intro e _
  rw [← mul_add,Commuting.loss,losingMass,← Finset.sum_add_distrib]
  have h : (∑ z, ‖M.clause q e z M.v‖ ^ 2) = 1 := by
    rw [(M.clause_pvm q e).total_mass,M.norm,one_pow]
  conv_rhs => rw [← mul_one (p e),← h]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp

theorem upper (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    ∀ x ∈ outcomes q t p, x ≤ 1 := by
  rintro _ ⟨V,_,_,_,M,rfl⟩
  have hn : 0 ≤ M.gameLoss q t p :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hp e).le (M.loss_nonneg q t e)
  linarith [win_loss q t p M ht]

theorem sup_to_approx (ht : ∑ e, p e = 1) (h : commutingValue q t p = 1) :
    ValueOne q t p := by
  intro ε he
  have ne : (outcomes q t p).Nonempty := by
    by_contra h'
    rw [commutingValue,Set.not_nonempty_iff_eq_empty.mp h',Real.sSup_empty] at h
    exact zero_ne_one h
  obtain ⟨x,⟨V,g,i,_,M,rfl⟩,hx⟩ := exists_lt_of_lt_csSup ne
    (show 1-ε < sSup (outcomes q t p) by rw [← commutingValue,h]; linarith)
  exact ⟨V,g,i,M,by linarith [win_loss q t p M ht]⟩

theorem tensor_to_sup (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) (h : TensorPerfect q t) :
    commutingValue q t p = 1 := by
  obtain ⟨V,g,i,c,M,e⟩ := projective_to_commuting q t p h
  have h₁ : 1 ∈ outcomes q t p := ⟨V,g,i,c,M,by linarith [win_loss q t p M ht]⟩
  exact le_antisymm (Real.sSup_le (upper q t p hp ht) zero_le_one)
    (le_csSup ⟨1,upper q t p hp ht⟩ h₁)


variable [Nonempty E] [∀ i, Fintype (Q i)]

theorem interactive_valid : Interactive q t ↔ Valid q t :=
  ⟨fun h => (obstruction q (score t)).mp (interactive_necessary q t h),
   fun h => (interactive_iff_finite q t).mpr (valid_strategy q t h).2⟩

theorem finite_dimension (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    commutingValue q t p = 1 ↔ TensorPerfect q t :=
  ⟨fun h => (finite_at_one q t p hp (sup_to_approx q t p ht h)).1,tensor_to_sup q t p hp ht⟩

/-- All four conditions are equivalent. They are linked by three biconditionals. -/
theorem four_player (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (commutingValue q t p = 1 ↔ TensorPerfect q t) ∧
    (TensorPerfect q t ↔ LatticeTest q t) ∧
    (LatticeTest q t ↔ Interactive q t) :=
  ⟨finite_dimension q t p hp ht, (perfect_iff_valid q t).trans (valid_lattice q t),
    (valid_lattice q t).symm.trans (interactive_valid q t).symm⟩

/-- Decision for a nonempty finite table. Encoding labels by integers allows
the algorithm to run without any noncomputable equivalence of finite types. -/
theorem decision {n : ℕ} [NeZero n] {d : Fin 4 → ℕ}
    (a : (i : Fin 4) → Fin n → Fin (d i)) (b : Fin n → ZMod r) (μ : Fin n → ℝ)
    (hp : ∀ e, 0 < μ e) (ht : ∑ e, μ e = 1) :
    (Algorithm.decideGame a b = true ↔ commutingValue a b μ = 1) ∧
    (Algorithm.decideGame a b = true ↔ TensorPerfect a b) ∧
    (Algorithm.decideGame a b = true ↔ LatticeTest a b) ∧
    (Algorithm.decideGame a b = true ↔ Interactive a b) := by
  exact ⟨(Algorithm.decide_tensor a b).trans (finite_dimension a b μ hp ht).symm,
    Algorithm.decide_tensor a b, (Algorithm.decide_valid a b).trans (valid_lattice a b),
    (Algorithm.decide_valid a b).trans (interactive_valid a b).symm⟩

#print axioms four_lattices
#print axioms finite_dimension
#print axioms four_player
#print axioms decision
end
end Xor4
