import Xor4.Gluing

/-!
# Carré conditionnel sur des espaces finis

Les poids nuls sont autorisés et s'annulent dans toutes les formules.
Un couple de colonnes incompatible reçoit une masse nulle. Ce choix
évite de changer le type des colonnes à chaque recollement.
-/

noncomputable section
namespace Xor4.Communication
open scoped BigOperators ComplexConjugate Classical
open Xor4.Quantum

variable {X Y : Type} [Fintype X] [Fintype Y]

structure Law (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

/-- Somme sur une fibre, y compris les fibres vides. -/
def part {M : Type*} [AddCommMonoid M] (c : X → Y) (f : X → M) (y : Y) : M :=
  ∑ x, if c x = y then f x else 0

lemma sum_part {M : Type*} [AddCommMonoid M] (c : X → Y) (f : X → M) :
    ∑ y, part c f y = ∑ x, f x := by
  unfold part
  rw [Finset.sum_comm]
  simp

variable {p : X → ℝ}

omit [Fintype Y] in
lemma part_nn (hp : Law p) (c : X → Y) (y : Y) : 0 ≤ part c p y := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact hp.nn _
  · exact le_rfl

omit [Fintype Y] in
lemma part_ge (hp : Law p) (c : X → Y) (x : X) : p x ≤ part c p (c x) := by
  have h (i : X) (_ : i ∈ Finset.univ) : 0 ≤ if c i = c x then p i else 0 :=
    ite_nonneg (hp.nn _) le_rfl
  simpa only [ite_true, part] using Finset.single_le_sum h (Finset.mem_univ x)

omit [Fintype Y] in
lemma part_pos (hp : Law p) (c : X → Y) {x : X} (hx : 0 < p x) : 0 < part c p (c x) :=
  hx.trans_le (part_ge hp c _)

/-- Deux copies tirées indépendamment dans la même fibre de c. -/
def glue (p : X → ℝ) (c : X → Y) (x : X × X) : ℝ :=
  if c x.2 = c x.1 then p x.1 * p x.2 / part c p (c x.1) else 0

omit [Fintype Y] in
lemma glue_pos (hp : Law p) (c : X → Y) {x y : X} (hx : 0 < p x) (hy : 0 < p y)
    (h : c x = c y) : 0 < glue p c (x,y) := by
  rw [glue, ite_eq_left h.symm]
  exact div_pos (mul_pos hx hy) (part_pos hp c hx)

omit [Fintype Y] in
lemma glue_marginal (hp : Law p) (c : X → Y) (x : X) : ∑ y, glue p c (x,y) = p x := by
  by_cases hx : p x = 0
  · simp [glue, hx]
  have hw := (part_pos hp c (lt_of_le_of_ne (hp.nn x) (Ne.symm hx))).ne'
  calc
    _ = p x * part c p (c x) / part c p (c x) := by
      conv_rhs => lhs ; rhs ; unfold part
      rw [Finset.mul_sum, Finset.sum_div]
      simp only [glue, mul_ite, mul_zero, ite_div, zero_div]
    _ = _ := mul_div_cancel_right₀ _ hw

omit [Fintype Y] in
lemma Law.glue (hp : Law p) (c : X → Y) : Law (glue p c) where
  nn x := by
    unfold Communication.glue
    split
    · exact div_nonneg (mul_nonneg (hp.nn _) (hp.nn _)) (part_nn hp c _)
    · exact le_rfl
  total := by
    rw [Fintype.sum_prod_type]
    simp only [glue_marginal hp c, hp.total]

/-- Développement du carré de la somme conditionnelle. -/
theorem square_identity (p : X → ℝ) (c : X → Y) (f : X → ℂ) :
    ((∑ y, ‖part c (fun x => (p x : ℂ) * f x) y‖ ^ 2 / part c p y : ℝ) : ℂ) =
      ∑ a : X × X, (glue p c a : ℂ) * (f a.1 * conj (f a.2)) := by
  let W := part c p
  let S := part c (fun x => (p x : ℂ) * f x)
  let B := fun y (a : X × X) =>
    if c a.1 = y then
      if c a.2 = y then ((p a.1 * p a.2 / W y : ℝ) : ℂ) * (f a.1 * conj (f a.2)) else 0
    else 0
  have he (y : Y) : ((‖S y‖^2 / W y : ℝ) : ℂ) = ∑ a, B y a := by
    rw [Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      Fintype.sum_prod_type]
    unfold S part
    rw [map_sum, Finset.sum_mul, Finset.sum_div]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Fintype.sum_congr _ _ fun z => ?_
    dsimp only [B]
    by_cases h : c x = y <;> by_cases k : c z = y <;>
      simp [h, k, div_eq_mul_inv]
    ring
  rw [Complex.ofReal_sum]
  change ∑ y, ((‖S y‖^2 / W y : ℝ) : ℂ) = _
  simp only [he]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun a => ?_
  unfold B
  rw [Fintype.sum_ite_eq]
  unfold glue W
  split <;> simp

/-- Cauchy-Schwarz pondéré, sans condition stricte de positivité des poids. -/
lemma weighted_square (W : Y → ℝ) (S : Y → ℂ) (hn : ∀ y, 0 ≤ W y)
    (ht : ∑ y, W y = 1) (hz : ∀ y, W y = 0 → S y = 0) :
    (∑ y, ‖S y‖)^2 ≤ ∑ y, ‖S y‖^2 / W y := by
  have he (y : Y) : Real.sqrt (W y) * (‖S y‖ / Real.sqrt (W y)) = ‖S y‖ := by
    by_cases hy : W y = 0
    · simp [hz y hy]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne (hn _) (Ne.symm hy))).ne'
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => Real.sqrt (W y)) (fun y => ‖S y‖ / Real.sqrt (W y))
  simp only [he, div_pow, Real.sq_sqrt (hn _), ht, one_mul] at h
  exact h

/-- Un test constant sur chaque fibre est supprimé au prix d'un carré.
Le facteur f peut être complexe et n'a pas à être local. -/
theorem conditional_square (hp : Law p) (c : X → Y) (ok : X → Prop)
    (hconst : ∀ x y, c x = c y → (ok x ↔ ok y)) (f : X → ℂ) :
    ‖∑ x, if ok x then (p x : ℂ) * f x else 0‖^2 ≤
      ‖∑ a : X × X, (glue p c a : ℂ) * (f a.1 * conj (f a.2))‖ := by
  let W := part c p
  let S := part c (fun x => (p x : ℂ) * f x)
  let T := part c (fun x => if ok x then (p x : ℂ) * f x else 0)
  have hz (y : Y) (h : W y = 0) : S y = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases he : c x = y
    · have h₀ : p x = 0 := le_antisymm
        ((part_ge hp c x).trans (by rw [he, show part c p y = 0 from h])) (hp.nn x)
      simp [h₀]
    · simp [he]
  have hTS (y : Y) : ‖T y‖ ≤ ‖S y‖ := by
    by_cases he : ∃ x, c x = y ∧ ok x
    · obtain ⟨x,hx,hox⟩ := he
      apply le_of_eq
      congr 1
      refine Fintype.sum_congr _ _ fun z => ?_
      by_cases h : c z = y
      · simp [h, (hconst x z (hx.trans h.symm)).mp hox]
      · simp [h]
    · have hT : T y = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        by_cases h : c z = y
        · simp [show ¬ok z from fun ho => he ⟨z,h,ho⟩]
        · simp [h]
      rw [hT, norm_zero]
      exact norm_nonneg _
  rw [← sum_part c, ← square_identity p c f, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (∑ y, ‖S y‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sum_le _ T).trans (Finset.sum_le_sum fun y _ => hTS y)
    _ ≤ _ := (weighted_square W S (part_nn hp c)
      ((sum_part c p).trans hp.total) hz).trans (le_abs_self _)

/-! ### Lois produits et recollement coordonnée par coordonnée -/

def iid (p : X → ℝ) (n : ℕ) (x : Fin n → X) : ℝ := ∏ j, p (x j)

lemma Law.iid (hp : Law p) (n : ℕ) : Law (iid p n) where
  nn _ := Finset.prod_nonneg fun _ _ => hp.nn _
  total := by
    have h := Fintype.prod_sum (fun (_ : Fin n) (x : X) => p x)
    simpa only [hp.total, Finset.prod_const_one, Communication.iid] using h.symm

omit [Fintype Y] in
lemma all_coordinates {n : ℕ} (f g : Fin n → Y) (u : Fin n → ℝ) :
    (∏ i, if f i = g i then u i else 0) = if f = g then ∏ i, u i else 0 := by
  by_cases h : f = g
  · simp [h]
  · have hh : ∃ i, f i ≠ g i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := hh
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [Fintype Y] in
lemma iid_part (p : X → ℝ) (c : X → Y) {n : ℕ} (y : Fin n → Y) :
    part (fun x : Fin n → X => c ∘ x) (iid p n) y = iid (part c p) n y := by
  unfold iid part
  rw [Fintype.prod_sum (fun (i : Fin n) (z : X) => if c z = y i then p z else 0)]
  refine Fintype.sum_congr _ _ fun x => ?_
  have hh := (all_coordinates (c ∘ x) y (p ∘ x)).symm
  by_cases h : c ∘ x = y
  · rw [ite_eq_left h] at hh ⊢
    exact hh
  · rw [ite_eq_right h] at hh ⊢
    exact hh

omit [Fintype Y] in
theorem iid_glue (p : X → ℝ) (c : X → Y) {n : ℕ} (x y : Fin n → X) :
    glue (iid p n) (fun z : Fin n → X => c ∘ z) (x,y) =
      iid (glue p c) n (fun i => (x i, y i)) := by
  simp only [glue, iid_part]
  unfold iid
  simp only [glue]
  have hEq := all_coordinates (c ∘ y) (c ∘ x) (fun i => p (x i) * p (y i) / part c p (c (x i)))
  simp only [Function.comp_apply] at hEq
  rw [hEq]
  by_cases h : c ∘ y = c ∘ x
  · simp only [ite_eq_left h, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Function.comp_apply]
  · simp only [ite_eq_right h]

variable {r : ℕ} [NeZero r]

/-- Phase du mot entier. -/
def mark (t : X → ZMod r) {n : ℕ} (x : Fin n → X) : ℂ :=
  root (∑ i, t (x i))

def diff (t : X → ZMod r) (z : X × X) : ZMod r := t z.1 - t z.2

omit [Fintype X] in
lemma mark_diff (t : X → ZMod r) {n : ℕ} (z : Fin n → X × X) :
    mark (diff t) z = mark t (Prod.fst ∘ z) * conj (mark t (Prod.snd ∘ z)) := by
  simp only [mark, diff, Function.comp_apply]
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, root_add, root_conj]

omit [Fintype X] in
lemma mark_product (t : X → ZMod r) {n : ℕ} (x : Fin n → X) :
    mark t x = ∏ i, root (t (x i)) := by
  suffices ∀ s : Finset (Fin n), root (∑ i ∈ s, t (x i)) = ∏ i ∈ s, root (t (x i)) by
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, root_add, ih]

lemma iid_mark (p : X → ℝ) (t : X → ZMod r) (n : ℕ) :
    ∑ x, (iid p n x : ℂ) * mark t x = (∑ e, (p e : ℂ) * root (t e))^n := by
  simpa only [iid, Complex.ofReal_prod, mark_product, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun (_ : Fin n) e => (p e : ℂ) * root (t e))).symm

/-- Une phase terminale de module un dont la moyenne a module au moins un
est constante sur tous les atomes de poids positif. -/
theorem mean_rigid (hp : Law p) (t : X → ZMod r)
    (h : 1 ≤ ‖∑ x, (p x : ℂ) * root (t x)‖) :
    ∀ x, 0 < p x → root (t x) = ∑ y, (p y : ℂ) * root (t y) := by
  let μ := ∑ x, (p x : ℂ) * root (t x)
  have he : ∑ x, p x * (root (t x) * conj μ).re = ‖μ‖ ^ 2 := by
    calc
      _ = ((∑ x, (p x : ℂ) * root (t x)) * conj μ).re := by
        rw [Finset.sum_mul, Complex.re_sum]
        refine Fintype.sum_congr _ _ fun x => ?_
        rw [mul_assoc, Complex.mul_re (p x : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by
        change (μ * conj μ).re = _
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hv : ∑ x, p x * ‖root (t x) - μ‖ ^ 2 = 1 - ‖μ‖ ^ 2 := by
    calc
      _ = ∑ x, (p x * (1 + ‖μ‖ ^ 2) - 2 * (p x * (root (t x) * conj μ).re)) := by
        refine Fintype.sum_congr _ _ fun x => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, norm_root]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.total, he]
        ring
  have hn (x : X) (_ : x ∈ Finset.univ) : 0 ≤ p x * ‖root (t x) - μ‖ ^ 2 :=
    mul_nonneg (hp.nn x) (sq_nonneg _)
  have hz : ∑ x, p x * ‖root (t x) - μ‖ ^ 2 = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg hn)
    rw [hv, sub_nonpos]
    exact one_le_pow₀ h
  intro x hx
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz x (Finset.mem_univ _)
  exact norm_sub_eq_zero_iff.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hx.ne'))

#print axioms conditional_square
#print axioms iid_glue
#print axioms mean_rigid

end Xor4.Communication
