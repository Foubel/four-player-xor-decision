import Xor4.ModFast
import Xor4.Torsion
import Xor4.BiasCriterion

/-! Executive statement on nonempty enumerated tables. If the table has n+1
rows, c = volume n = (n+1).choose 2. A public upper bound r ≤ 2^k is only
used for the size assertions. No lower bound on the positive weights is an
input to either Boolean function. See also four_player on arbitrary types. -/
namespace Xor4
noncomputable section
open Quantum Communication Point

variable {n r k : ℕ} [NeZero r] {d : Player → ℕ}

theorem certificate (q : (i : Player) → Fin (n+1) → Fin (d i))
    (t : Fin (n+1) → ZMod r) (p : Fin (n+1) → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) (hk : r ≤ 2^k) :
    (Algorithm.runGame q t = Modular.runModulus q t) ∧
    (Modular.runModulus q t = true ↔ commutingValue q t p = 1) ∧
    (commutingValue q t p = 1 ↔ tensorValue q t p = 1) ∧
    (commutingValue q t p = 1 ↔ TensorPerfect q t) ∧
    (commutingValue q t p = 1 ↔ LatticeTest q t) ∧
    (commutingValue q t p = 1 ↔ Interactive q t) ∧
    (commutingValue q t p = 1 ↔ TensorSmall q t (2^(k + payload n k))) ∧
    (commutingValue q t p = 1 ↔ TalkSmall q t (4 * payload n k)) := by
  obtain ⟨a,b,c⟩ := four_player q t p hp ht
  have j := resource_equivalence q t p hp ht hk
  rw [Algorithm.runGame_eq,Modular.runModulus_decide]
  exact ⟨rfl,(decision q t p hp ht).1,a.trans (tensor_supremum q t p hp ht).symm,
    a,a.trans b,a.trans (b.trans c),j⟩

#print axioms certificate
end
end Xor4
