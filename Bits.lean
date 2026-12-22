import Bits.BinaryIO
import Bits.KernelTime
import Bits.Probes

/-! Executive statement. The algorithm consumes the canonical bit string.
Its running charge is that of the binary interpreter, not of the two
reference implementations. No distribution is an input to the machine. -/
namespace Bits
open Xor4 Xor4.Quantum Xor4.Communication
open Encoding (game L)
open BinaryIO (answer bill)

theorem four_player_bit_decision {n r : ℕ} [NeZero n] [NeZero r] {d : Fin 4 → ℕ}
    (q : (i : Fin 4) → Fin n → Fin (d i)) (t : Fin n → ZMod r) (p : Fin n → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    let l := (game q t).wire
    answer l = Algorithm.runGame q t ∧
    answer l = Modular.runModulus q t ∧
    (answer l = true ↔ commutingValue q t p = 1) ∧
    (answer l = true ↔ tensorValue q t p = 1) ∧
    (answer l = true ↔ TensorPerfect q t) ∧
    (answer l = true ↔ LatticeTest q t) ∧
    (answer l = true ↔ Interactive q t) ∧
    (answer l = true ↔ TensorSmall q t (2^(r.size + payload (n-1) r.size))) ∧
    (answer l = true ↔ TalkSmall q t (4 * payload (n-1) r.size)) ∧
    bill l ≤ 129*11000000^3 * 9^42 * (l.length+2)^84 ∧
    bill l ≤ 129*11000000^3 * 9^42 * (8*(L q t+1)^2+2)^84 := by
  obtain ⟨a,b,c,h,e,f,g,j⟩ := BinaryIO.certificate (game q t) p hp ht
  obtain ⟨k,u⟩ := Encoding.witnesses q t p hp ht
  have v := BinaryIO.answer_iff (game q t).wire
  exact ⟨a,b,c,h,e,f,g,v.trans k,v.trans u,j,
    (BinaryIO.bill_le _).trans (Encoding.time_bound q t)⟩
end Bits
