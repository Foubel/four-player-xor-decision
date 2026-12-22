import Xor4.Refined
import Xor4.Modular

/-! A uniform decision modulus with polynomial bit length.
No factorization, selection of minors, or integer normal forms at run time. -/
noncomputable section
namespace Xor4.Modular
open Quantum Quantum.ClassTwo
variable {n m r : ℕ} {d : Fin 4 → ℕ}

theorem strip (b c s : ℕ) (hs : 0 < s) (h : s ≤ 2^c) :
    ∃ a : ℕ, b.Coprime a ∧ s ∣ b^c * a := by
  induction c generalizing s with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : s = 1 := by omega
    exact ⟨1,by simp,one_dvd _⟩
  | succ c ih =>
    by_cases hco : b.Coprime s
    · exact ⟨s,hco,Nat.dvd_mul_left _ _⟩
    let l := Nat.gcd b s
    have hl : 2 ≤ l := by
      have hh : l ≠ 1 := hco
      have hn : l ≠ 0 := by
        intro he
        have h' : l ∣ s := Nat.gcd_dvd_right b s
        rw [he,zero_dvd_iff] at h'
        omega
      omega
    obtain ⟨t,ht⟩ := show l ∣ s from Nat.gcd_dvd_right b s
    rw [ht,pow_succ] at h
    have ht' : 0 < t := by by_contra! h'; rw [ht,Nat.eq_zero_of_le_zero h',mul_zero] at hs; omega
    have he : t ≤ 2^c := by
      have hh := Nat.mul_le_mul_right t hl
      omega
    obtain ⟨a,ha,hd⟩ := ih t ht' he
    refine ⟨a,ha,?_⟩
    rw [ht,pow_succ',mul_assoc]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hd

def budget (n r : ℕ) := (2*r)^(Point.volume n + 1)

theorem uniform_kernel (g : Fin n → Columns d ℤ) (hg : ∀ e i, IsPoint (g e i))
    (hr : 0 < r) (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ r = 1)
    (x : (FreeGroup.lift g).range) (hx : ClassTwo.reduce d (budget n r) x.val = 1) :
    χ x = 1 := by
  obtain ⟨s,u,hs,hu,hl,hA,hC⟩ := sparse_bounds g hg
  obtain ⟨a,ha,hd⟩ := strip (2*r) (Point.volume n) (s*u) (Nat.mul_pos hs hu) hl
  have he : r*u*s ∣ budget n r * a := by
    rw [budget,pow_succ',mul_assoc (2*r),show r*u*s = r*(s*u) by ring]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_left _ _) hd
  have ho : Odd a := Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_left (Nat.dvd_mul_right _ _) ha)
  have he' : (χ x)^a = 1 := by
    rw [← map_pow]
    apply kernel_dilated g (fun e i => (hg e i).simple) hr hs hu hA hC χ hχ
    apply reduction_of_dvd he
    obtain ⟨k,rfl⟩ := ho
    rw [Subgroup.coe_pow]
    exact reduction_odd_power hx k
  have hc : r.Coprime a := Nat.Coprime.of_dvd_left (Nat.dvd_mul_left _ _) ha
  have hg' := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hχ x)) (orderOf_dvd_of_pow_eq_one he')
  rw [hc.gcd_eq_one, Nat.dvd_one,orderOf_eq_one_iff] at hg'
  exact hg'

theorem budget_bits {k : ℕ} (hk : r ≤ 2^k) :
    budget n r ≤ 2 ^ ((1+k)*(Point.volume n + 1)) := by
  rw [budget, pow_mul, pow_add 2 1 k, pow_one]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hk) _

#print axioms uniform_kernel
end Xor4.Modular
