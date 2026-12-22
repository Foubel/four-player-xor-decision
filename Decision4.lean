import Bits
import Bridge

/-! The binary wire decision and the unsigned cancellation convention. -/
namespace Bits
theorem binary_no_refutation {n : ℕ} [NeZero n] {d : Fin 4 → ℕ}
    (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod 2)
    (p : Fin n → ℝ) (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    BinaryIO.answer (Encoding.game q t).wire = true ↔ ¬ Xor4.BinaryBridge.Refutation q t := by
  have h := four_player_bit_decision q t p hp ht
  exact h.2.2.2.2.2.1.trans (Xor4.BinaryBridge.lattice_iff q t)
end Bits
