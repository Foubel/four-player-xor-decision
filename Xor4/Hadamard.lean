import Xor4.Minor
import Mathlib.Analysis.Matrix.PosDef

/-!
A uniform Hadamard bound for the selected minor. We apply the arithmetic
and geometric mean inequality to the eigenvalues of the real Gram matrix.
The trace proof avoids division by the rank and includes the empty minor.
-/
namespace Xor4.Quantum.ClassTwo
variable {I J : Type} [Fintype I] [Fintype J]

/-- The arithmetic and geometric mean bound with a positive upper bound
on the mean. This form also handles an empty index type. -/
private theorem prod_bound (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {c : ℝ} (hc : 0 < c)
    (hs : (∑ i, x i) ≤ ∑ _ : I, c) :
    (∏ i, x i) ≤ c ^ Fintype.card I := by
  have he : (∑ i, (x i / c - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib,← Finset.sum_div,sub_nonpos,div_le_iff₀ hc,
      Finset.sum_mul]
    simpa only [one_mul] using hs
  calc
    ∏ i, x i ≤ ∏ i, (Real.exp (x i / c - 1) * c) := by
      apply Finset.prod_le_prod₀ (fun i _ => hx i)
      intro i _
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x i / c - 1)) hc.le
      rwa [sub_add_cancel,div_mul_cancel₀ _ hc.ne'] at h
    _ ≤ c ^ Fintype.card I := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.prod_const,Finset.card_univ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr he) (pow_nonneg hc.le (Fintype.card I))

/-- Uniform column bound over the reals. -/
theorem hadamard_uniform [DecidableEq I] (A : Matrix I I ℝ)
    {b : ℝ} (hb : 0 < b) (h : ∀ j, ∑ i, (A i j)^2 ≤ b^2) :
    |A.det| ≤ b ^ Fintype.card I := by
  let G := A.conjTranspose * A
  have hp : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have htr : (∑ i, hp.eigenvalues i) ≤ ∑ _ : I, b^2 := by
    have e : G.trace = ∑ i, hp.eigenvalues i := hp.trace_eq_sum_eigenvalues
    rw [← e]
    apply Finset.sum_le_sum
    intro j _
    change (A.conjTranspose * A) j j ≤ b^2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using h j
  apply abs_le_of_sq_le_sq _ (pow_nonneg hb.le _)
  calc
    A.det ^ 2 = G.det := by
      simp only [G,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.det_mul,
        Matrix.det_transpose,pow_two]
    _ = ∏ i, hp.eigenvalues i := hp.det_eq_prod_eigenvalues
    _ ≤ (b^2) ^ Fintype.card I :=
      prod_bound _ (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A) (pow_pos hb _) htr
    _ = (b ^ Fintype.card I)^2 := by rw [← pow_mul,← pow_mul,mul_comm]

/-- Integral version for any positive integral radius. -/
theorem hadamard_natAbs [DecidableEq I] (A : Matrix I I ℤ)
    {b : ℕ} (hb : 0 < b) (h : ∀ j, ∑ i, (A i j)^2 ≤ (b : ℤ)^2) :
    A.det.natAbs ≤ b ^ Fintype.card I := by
  have hdet : |(A.det : ℝ)| ≤ (b : ℝ) ^ Fintype.card I := by
    rw [Int.cast_det]
    apply hadamard_uniform _ (by exact_mod_cast hb)
    intro j
    simp only [Matrix.map_apply]
    exact_mod_cast h j
  have h' : |A.det| ≤ (b : ℤ) ^ Fintype.card I := by exact_mod_cast hdet
  rw [← Int.natCast_natAbs] at h'
  exact_mod_cast h'

/-- The clearing integer can be chosen at most the column radius raised
to the number of input columns, with no full-rank assumption. -/
theorem bounded_clear (v : J → I → ℤ) {b : ℕ} (hb : 0 < b)
    (hv : ∀ j, ∑ i, (v j i)^2 ≤ (b : ℤ)^2) :
    ∃ s : ℕ, 0 < s ∧ s ≤ b ^ Fintype.card J ∧ Clears (AddSubgroup.closure (Set.range v)) s := by
  obtain ⟨k,rows,cols,hdet,hclears⟩ := choose_minor v
  let A := Matrix.of fun i j => v (cols j) (rows i)
  refine ⟨A.det.natAbs,Int.natAbs_pos.mpr hdet,?_,hclears⟩
  have hk := Fintype.card_le_of_injective cols cols.injective
  refine le_trans (hadamard_natAbs A hb ?_) (Nat.pow_le_pow_right hb hk)
  intro j
  calc
    ∑ i, (A i j)^2 = ∑ t ∈ Finset.univ.map rows, (v (cols j) t)^2 :=
      (Finset.sum_map _ rows (fun t => (v (cols j) t)^2)).symm
    _ ≤ ∑ t, (v (cols j) t)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (b : ℤ)^2 := hv _

/-- Four signed unit entries per column give a Euclidean radius of two. -/
theorem sparse_clear (v : J → I → ℤ) (hv : ∀ j, ∑ i, (v j i)^2 ≤ 4) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 2 ^ Fintype.card J ∧ Clears (AddSubgroup.closure (Set.range v)) s := by
  exact bounded_clear v (by decide : 0 < 2) (fun j => by norm_num; exact hv j)

#print axioms sparse_clear
end Xor4.Quantum.ClassTwo
