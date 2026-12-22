import Bits.Decide
import Bits.Time

/-! A sharper bound for the actual program. The cubic tariff combines
the number of charged transactions with the cost per transaction. -/

namespace Bits.RAM
def depthStep (a b c : ℕ) := max 2 (max a (max b (c+1)))
def depth (p : P) := measure depthStep p

theorem count_bound (w a b c d e f h i j : ℕ)
    (ha : a ≤ 544 * d * (w+1)^h) (hb : b ≤ 544 * e * (w+1)^i)
    (hc : c ≤ 544 * f * (w+1)^j) :
    stepCap w a b c ≤ 544 * countStep d e f * (w+1)^depthStep h i j := by
  let X := (w+1)^depthStep h i j
  have hh : a ≤ 544*d*X := ha.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold depthStep; omega)))
  have hi : b ≤ 544*e*X := hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold depthStep; omega)))
  have hj : w*c ≤ 544*f*X := by
    calc
      w*c ≤ (w+1)*(544*f*(w+1)^j) := Nat.mul_le_mul (by omega) hc
      _ = 544*f*(w+1)^(j+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (by unfold depthStep; omega))
  have hs : (w+1)^2 ≤ X := Nat.pow_le_pow_right (by omega) (by unfold depthStep; omega)
  change 512*(w+1)^2 + a + b + w*(c+32) ≤ 544 * (1+d+e+f) * X
  nlinarith [show w ≤ (w+1)^2 by nlinarith]

theorem cap_depth (w : ℕ) (p : P) : cap w p ≤ 544 * nodes p * (w+1)^depth p := by
  unfold cap nodes depth
  induction p <;> simp only [measure] <;> apply count_bound <;>
    first | assumption | exact Nat.zero_le _

end Bits.RAM

namespace Bits.Wire
set_option maxHeartbeats 1500000 in
theorem program_nodes : RAM.nodes program = 4880 := by rfl
set_option maxHeartbeats 1500000 in
theorem program_depth : RAM.depth program = 14 := by rfl

theorem cap_program (w : ℕ) : RAM.cap w program ≤ 2654720 * (w+1)^14 := by
  simpa only [program_nodes, program_depth] using RAM.cap_depth w program

theorem cells (l : List Bool) : inputCells (input l) = 3*l.length+2 := by
  simp only [input,encL,inputCells]
  suffices h : listCells (l.map bit) = 3*l.length by omega
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,listCells,bit,inputCells,List.length_cons] at *; omega
theorem input_ok (l : List Bool) : Small (width l.length) (input l) := by
  simp only [input, encL, Small]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  have := width_ok l.length
  cases a <;> simp only [bit, Small] <;> apply small <;> simp
  omega

theorem cells_fit (l : List Bool) : inputCells (input l) + 2 ≤ width l.length := by
  rw [cells]; unfold width; nlinarith

theorem gen_bound (w : ℕ) : RAM.generation w ≤ 160000*(w+1)^14 := by
  have h : RAM.library w ≤ 400*(w+1)^2 := by
    unfold RAM.library RAM.slots; nlinarith
  calc
    _ ≤ (400*(w+1)^2)^2 := (RAM.generation_le w).trans (Nat.pow_le_pow_left h _)
    _ = 160000*(w+1)^4 := by rw [mul_pow,← pow_mul]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

def bound (w : ℕ) := 11000000*(w+1)^14
def poly (n : ℕ) := 129*11000000^3 * 9^42 * (n+2)^84

theorem footprint (l : List Bool) :
    RAM.width program (width l.length) (input l) ≤ bound (width l.length) := by
  let w := width l.length
  have h := cap_program w
  have h₁ := cells_fit l
  have h₂ : w+1 ≤ (w+1)^14 := Nat.le_self_pow (by decide) _
  change w + inputCells (input l) + 4 * RAM.cap w program + 2 ≤ 11000000*(w+1)^14
  change _ ≤ w at h₁
  omega

theorem transactions (l : List Bool) :
    RAM.units program (width l.length) (width_ok _) (input l) (input_ok l)
    ≤ bound (width l.length) := by
  let w := width l.length
  have h := cap_program w
  have h₁ : inputCells (input l) + 2 ≤ w := cells_fit l
  have h₂ : w+1 ≤ (w+1)^14 := Nat.le_self_pow (by decide) _
  have h₃ := gen_bound w
  have h₄ := (RAM.execute program w (width_ok _) (input l) (input_ok l)).bound
  unfold RAM.units bound
  rw [program_nodes]
  change 2 + 4880 + RAM.generation w + (RAM.execute program w _ (input l) _).work ≤ 11000000*(w+1)^14
  omega

/-- Count a length pass, formation of the width and reading the output
in addition to the interpreter. This budget is intentionally generous. -/
def overhead (l : List Bool) := 1024 * (width l.length + 1)^3
def cost (l : List Bool) := overhead l +
  bitTime program (width l.length) (width_ok _) (input l) (input_ok l)

theorem polynomial (l : List Bool) : cost l ≤ poly l.length := by
  let w := width l.length
  have h : w+1 ≤ (w+1)^14 := Nat.le_self_pow (by decide) _
  have h₁ : overhead l ≤ (bound w)^3 := by
    calc
      _ ≤ 1024 * ((w+1)^14)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ ≤ _ := by unfold bound; rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  have h₂ : w+1 ≤ 9*(l.length+2)^2 := by
    unfold w width
    have hp : 0 < (l.length+2)^2 := by positivity
    omega
  calc
    _ ≤ (bound w)^3 + (128*(bound w)^2)*(bound w) := Nat.add_le_add h₁
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (footprint l) _)) (transactions l))
    _ = 129*11000000^3 * (w+1)^42 := by
      rw [show (bound w)^3 + 128*(bound w)^2 * bound w = 129*(bound w)^3 by ring]
      unfold bound; rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ 129*11000000^3 * (9*(l.length+2)^2)^42 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = _ := by unfold poly; rw [mul_pow,← pow_mul,← mul_assoc]

end Bits.Wire
