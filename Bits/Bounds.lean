import Bits.Parse

namespace Bits.Wire
theorem width_ok (a : ℕ) : 8 ≤ width a := by unfold width; exact Nat.le_mul_of_pos_right _ (by positivity)
theorem fits (a : ℕ) : a ≤ width a := by unfold width; nlinarith

namespace Game
variable (s : Game)

def expo : ℕ := Xor4.Point.volume s.n + 1
def m : ℕ := Xor4.Modular.budget s.n s.r
def b : ℕ := (1+s.k)*s.expo+1
theorem lower : 2*s.r ≤ s.m := by
  change _ ≤ (2*s.r)^(Xor4.Point.volume s.n+1)
  exact Nat.le_self_pow (by omega) _
theorem hm : 1 < s.m := by have := s.lower; have := s.hr; omega
instance instM (s : Game) : NeZero s.m := ⟨by have := s.hm; omega⟩
theorem divides : s.r ∣ s.m := by
  unfold m Xor4.Modular.budget
  rw [pow_succ]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
theorem mb : s.m < 2 ^ s.b := by
  have h : s.m ≤ 2 ^ ((1+s.k)*s.expo) := Xor4.Modular.budget_bits s.hrk.le
  unfold b
  rw [pow_succ]
  have := s.hm
  omega
theorem packed : (1+s.k)*(s.n+1) ≤ s.size := by
  rw [s.size_formula]
  have h := Nat.mul_le_mul_right s.n s.kpos
  nlinarith
theorem kn : s.k + 1 ≤ s.size ∧ 5*s.n+1 ≤ s.size := by
  rw [s.size_formula]
  have := Nat.mul_le_mul_left (5*s.n+1) s.kpos
  omega
theorem kw : s.k+1 ≤ width s.size := s.kn.1.trans (fits _)
theorem nw : 5*s.n+1 ≤ width s.size := s.kn.2.trans (fits _)
theorem area : 5*s.n+5*(s.n*s.n) ≤ width s.size := by
  have hn := s.kn.2
  have h := Nat.mul_le_mul (show s.n ≤ s.size by omega) (show s.n ≤ s.size by omega)
  unfold width
  nlinarith
theorem expo_formula : s.expo = ((s.n+1)*s.n)/2+1 := by
  simp [expo,Xor4.Point.volume,Nat.choose_two_right]
theorem expoW : s.expo ≤ width s.size := by
  rw [s.expo_formula,Nat.add_mul,one_mul]
  have := s.area
  have := width_ok s.size
  omega
theorem hb : 2*s.b+2 ≤ width s.size := by
  have h1 : s.expo ≤ (s.n+1)*(s.n+1) := by
    rw [s.expo_formula,Nat.mul_add (s.n+1) s.n 1,mul_one]
    omega
  have hn := s.kn.2
  have h2 := calc
    (1+s.k)*s.expo ≤ (1+s.k)*((s.n+1)*(s.n+1)) := Nat.mul_le_mul_left _ h1
    _ = (1+s.k)*(s.n+1)*(s.n+1) := (mul_assoc ..).symm
    _ ≤ s.size*(s.size+1) := Nat.mul_le_mul s.packed (by omega)
  unfold width b
  nlinarith
theorem mw : s.m < 2^width s.size := powBound s.mb s.hb le_rfl
theorem rwid : s.r < 2^width s.size := by have := s.mw; have := s.lower; omega
theorem end_field {u : ℕ} (h : u < 5*s.n+1) : s.k+1+u*s.k+s.k ≤ s.size := by
  rw [s.size_formula]
  have ht := Nat.mul_le_mul_right s.k h
  rw [Nat.succ_mul] at ht
  omega
end Game
end Bits.Wire
