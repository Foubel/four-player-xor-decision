import Bits.Polynomial

/-! A single decision machine on *all* bit strings. In the theorem about
actual games, probabilities are arbitrary witnesses of full support.
No real number is passed to the machine. -/
namespace Bits.Wire
open Xor4 Xor4.Quantum Xor4.Communication

def report (l : List Bool) := runRAM program (width l.length) (width_ok _) (input l) (input_ok l)
def value (l : List Bool) : ℕ := (report l).num
def charge (l : List Bool) := overhead l + (report l).bill program (width l.length) (input l)

theorem charge_eq (l : List Bool) : charge l = cost l := by
  unfold charge report cost
  rw [runRAM_bill]

theorem time_bound (l : List Bool) :
    charge l ≤ 129*11000000^3 * 9^42 * (l.length+2)^84 :=
  (charge_eq l).le.trans (polynomial l)

theorem value_eq (l : List Bool) : value l = (run l).num :=
  runRAM_num program _ _ _ _

theorem bad (l : List Bool) (h : ¬ ∃ s : Game, s.wire = l) : value l = 0 := by
  rw [value_eq,run_invalid l h]; rfl

theorem good (s : Game) : value s.wire = s.answer.toNat := by
  rw [value_eq,run_on_wire]; rfl

def Language (l : List Bool) : Prop :=
  ∃ s : Game, s.wire = l ∧ TensorPerfect s.q s.t

theorem value_iff (s : Game) : value s.wire = 1 ↔ s.answer = true := by
  rw [good]; cases s.answer <;> simp

theorem tensor_iff (s : Game) : value s.wire = 1 ↔ TensorPerfect s.q s.t := by
  rw [value_iff,Game.answer_eq,Modular.viaModulus_eq]
  let p (_ : Fin s.n) : ℝ := (s.n : ℝ)⁻¹
  have hn : (0 : ℝ) < s.n := by exact_mod_cast s.hn
  have hp (e : Fin s.n) : 0 < p e := inv_pos.mpr hn
  have ht : ∑ e, p e = 1 := by simp [p,hn.ne']
  exact (Xor4.decision s.q s.t p hp ht).2.1

theorem total (l : List Bool) :
    (value l = 0 ∨ value l = 1) ∧ (value l = 1 ↔ Language l) ∧
    charge l ≤ 129*11000000^3 * 9^42 * (l.length+2)^84 := by
  refine ⟨?_,⟨?_,?_⟩,time_bound l⟩
  · by_cases h : ∃ s : Game, s.wire = l
    · obtain ⟨s,rfl⟩ := h
      rw [good]; cases s.answer <;> simp
    · exact Or.inl (bad l h)
  · intro hx
    by_cases h : ∃ s : Game, s.wire = l
    · obtain ⟨s,rfl⟩ := h
      exact ⟨s,rfl,(tensor_iff _).mp hx⟩
    · rw [bad l h] at hx; contradiction
  · rintro ⟨s,rfl,ht⟩
    exact (tensor_iff _).mpr ht

/-- The two equalities with the old implementations concern their
answers. The measured execution is that of `program` alone. -/
theorem certified (s : Game) (p : Fin s.n → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (value s.wire = (Algorithm.runGame s.q s.t).toNat) ∧
    (value s.wire = (Modular.runModulus s.q s.t).toNat) ∧
    (value s.wire = 1 ↔ commutingValue s.q s.t p = 1) ∧
    (value s.wire = 1 ↔ tensorValue s.q s.t p = 1) ∧
    (value s.wire = 1 ↔ TensorPerfect s.q s.t) ∧
    (value s.wire = 1 ↔ LatticeTest s.q s.t) ∧
    (value s.wire = 1 ↔ Interactive s.q s.t) ∧
    charge s.wire ≤ 129*11000000^3 * 9^42 * (s.wire.length+2)^84 := by
  obtain ⟨a,b,c,d,e⟩ := s.decision p hp ht
  have eq := value_iff s
  exact ⟨(good _).trans (congrArg Bool.toNat a),
    (good _).trans (congrArg Bool.toNat
      (s.answer_eq.trans (Modular.runModulus_eq s.q s.t).symm)),
    eq.trans b, (eq.trans c).trans (tensor_supremum _ _ _ hp ht).symm,
    eq.trans c, eq.trans d, eq.trans e, time_bound _⟩

end Bits.Wire
