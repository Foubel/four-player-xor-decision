import Bits.Decision
import Mathlib.Data.Nat.Bits

/-! Canonical encoding of a nonempty finite table. Only labels which occur
in the input enter the field width. The ambient dimensions are arbitrary. -/
namespace Bits.Encoding

open Xor4 Xor4.Quantum Xor4.Communication

variable {n r : ℕ} {d : Fin 4 → ℕ}

private theorem digits_le {x b : ℕ} : x.size ≤ b ↔ x < 2 ^ b := by
  induction x using Nat.binaryRec' generalizing b with
  | zero => change 0 ≤ b ↔ _; simp
  | bit d x h ih =>
    have hs : (Nat.bit d x).size = x.size.succ :=
      Nat.binaryRec_eq _ _ (.inr h)
    rw [hs]
    cases b with
    | zero => simp [Nat.bit_ne_zero_iff.mpr h]
    | succ b => rw [Nat.succ_le_succ_iff, ih, Nat.bit_lt_two_pow_succ_iff]

/-- The minimum common width for the alphabet size and question labels. -/
def k (r : ℕ) (q : Reduction.Table d n) : ℕ :=
  max r.size (Finset.univ.sup fun i => Finset.univ.sup fun e => (q i e).val.size)

/-- Sum of binary lengths with one extra unit per input row. -/
def L (q : Reduction.Table d n) (t : Fin n → ZMod r) :=
  n + r.size + (∑ i, ∑ e, (q i e).val.size) + ∑ e, (t e).val.size

theorem k_le_iff (r : ℕ) (q : Reduction.Table d n) (b : ℕ) :
    k r q ≤ b ↔ r < 2 ^ b ∧ ∀ i e, (q i e).val < 2 ^ b := by
  simp only [k, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, digits_le]

theorem k_le (q : Reduction.Table d n) (t : Fin n → ZMod r) : k r q ≤ L q t := by
  unfold k L
  refine max_le (by omega) (Finset.sup_le fun i hi => Finset.sup_le fun e he => ?_)
  have h₁ : (q i e).val.size ≤ ∑ j, (q i j).val.size :=
    Finset.single_le_sum (f := fun j => (q i j).val.size) (fun _ _ => Nat.zero_le _) he
  have h₂ : (∑ j, (q i j).val.size) ≤ ∑ a, ∑ j, (q a j).val.size :=
    Finset.single_le_sum (f := fun a => ∑ j, (q a j).val.size) (fun _ _ => Nat.zero_le _) hi
  omega

variable [NeZero n] [NeZero r]

/-- Every nonempty table has a canonical representation, without relabelling. -/
def game (q : Reduction.Table d n) (t : Fin n → ZMod r) : Wire.Game where
  n := n
  d := d
  r := r
  k := k r q
  q := q
  t := t
  hn := NeZero.pos n
  hr := NeZero.pos r
  hrk := ((k_le_iff r q _).mp le_rfl).1
  hq := ((k_le_iff r q _).mp le_rfl).2

theorem size_le (q : Reduction.Table d n) (t : Fin n → ZMod r) :
    (game q t).wire.length ≤ 8 * (L q t + 1)^2 := by
  have hn : n ≤ L q t := by unfold L; omega
  have hk := k_le q t
  change (game q t).size ≤ _
  rw [Wire.Game.size_formula]
  change k r q + 1 + (5*n+1)*k r q ≤ _
  have h := Nat.mul_le_mul (show 5*n+1 ≤ 5*L q t+1 by omega) hk
  nlinarith

theorem time_bound (q : Reduction.Table d n) (t : Fin n → ZMod r) :
    Wire.charge (game q t).wire ≤ 129*11000000^3 * 9^42 * (8*(L q t+1)^2 + 2)^84 :=
  (Wire.time_bound (game q t).wire).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (size_le q t) 2) _))

/-- The measured execution is that of the binary decision program. -/
theorem certified (q : Reduction.Table d n) (t : Fin n → ZMod r) (p : Fin n → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (Wire.value (game q t).wire = (Algorithm.runGame q t).toNat) ∧
    (Wire.value (game q t).wire = (Modular.runModulus q t).toNat) ∧
    (Wire.value (game q t).wire = 1 ↔ commutingValue q t p = 1) ∧
    (Wire.value (game q t).wire = 1 ↔ tensorValue q t p = 1) ∧
    (Wire.value (game q t).wire = 1 ↔ TensorPerfect q t) ∧
    (Wire.value (game q t).wire = 1 ↔ LatticeTest q t) ∧
    (Wire.value (game q t).wire = 1 ↔ Interactive q t) ∧
    Wire.charge (game q t).wire ≤ 129*11000000^3 * 9^42 * (8*(L q t+1)^2 + 2)^84 := by
  obtain ⟨a,b,c,h,e,f,g,_⟩ := Wire.certified (game q t) p hp ht
  exact ⟨a,b,c,h,e,f,g,time_bound q t⟩

/-- Resource bounds use the bit length of r alone, even for large labels. -/
theorem witnesses (q : Reduction.Table d n) (t : Fin n → ZMod r) (p : Fin n → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (Wire.value (game q t).wire = 1 ↔
      TensorSmall q t (2^(r.size + payload (n-1) r.size))) ∧
    (Wire.value (game q t).wire = 1 ↔ TalkSmall q t (4 * payload (n-1) r.size)) := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ a =>
    obtain ⟨_,_,c,_⟩ := certified q t p hp ht
    obtain ⟨_,_,_,_,_,_,s,h⟩ := Xor4.certificate q t p hp ht (digits_le.mp (le_rfl : r.size ≤ r.size)).le
    exact ⟨c.trans s, c.trans h⟩

/-- Binary field lengths with the extra row units stay within a factor two
of the wire length. This holds even when most labels are zero. -/
theorem L_le (q : Reduction.Table d n) (t : Fin n → ZMod r) :
    L q t ≤ 2 * (game q t).wire.length := by
  let b := k r q
  have hr : r.size ≤ b := le_max_left _ _
  have hq : (∑ i, ∑ e, (q i e).val.size) ≤ 4 * (n * b) := by
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin n, b :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ =>
          digits_le.mpr ((game q t).hq i e)
      _ = _ := by simp
  have ht : (∑ e, (t e).val.size) ≤ n * b := by
    calc
      _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun e _ =>
        digits_le.mpr ((ZMod.val_lt _).trans (game q t).hrk)
      _ = _ := by simp
  have hb : 1 ≤ b := (game q t).kpos
  have hn : n ≤ n * b := Nat.le_mul_of_pos_right _ hb
  change _ ≤ 2 * (game q t).size
  rw [Wire.Game.size_formula]
  change L q t ≤ 2 * (b+1+(5*n+1)*b)
  unfold L
  nlinarith

omit [NeZero r] in
/-- Polynomial budgets for the local dimension exponent and protocol bits. -/
theorem witness_bounds (q : Reduction.Table d n) (t : Fin n → ZMod r) :
    r.size + payload (n-1) r.size ≤ 3 * (L q t + 1)^4 ∧
    4 * payload (n-1) r.size ≤ 8 * (L q t + 1)^4 := by
  let A := L q t + 1
  have hn : n ≤ A := by unfold A L; omega
  have hb : r.size ≤ A := by unfold A L; omega
  have hv : Point.volume (n-1) ≤ A^2 := by
    rw [Point.volume, Nat.choose_two_right]
    have hn' := NeZero.pos n
    exact (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
  have hk : r.size ≤ A^2 := hb.trans (Nat.le_self_pow (by decide) _)
  have hc : payload (n-1) r.size ≤ 2 * A^4 := by
    calc
      _ ≤ 2 * A^2 * A^2 := Nat.mul_le_mul (by omega) hv
      _ = _ := by ring
  have hs : r.size ≤ A^4 := hb.trans (Nat.le_self_pow (by decide) _)
  change r.size + payload (n-1) r.size ≤ 3 * A^4 ∧ 4 * payload (n-1) r.size ≤ 8 * A^4
  omega
#print axioms certified
#print axioms witnesses
#print axioms witness_bounds
end Bits.Encoding
