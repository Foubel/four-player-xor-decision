import Xor4.Cells
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Stratégie parfaite à quatre lecteurs à partir d'un caractère fini

Ce fichier traite la réalisation quantique en coordonnées. Il suppose fournis les
groupes locaux, le sous-groupe de leur produit et le caractère donnant les phases
relatives des clauses. Les matrices sont indexées par les bases de calcul, et
les horloges appartiennent à `ZMod r`. Le caractère standard est primitif y
compris pour un module composé. Les joueurs mesurent par un changement de base
unitaire local suivi d'une lecture du registre d'horloge.

Les matrices ont l'indice de sortie à gauche. En particulier, une translation
à gauche par g envoie le coefficient d'indice x vers l'indice g*x.
-/

noncomputable section

open scoped ComplexConjugate BigOperators Matrix
open Matrix

namespace Xor4.Quantum

abbrev Player := Fin 4

variable {r : ℕ} [NeZero r]

/-- Racine étiquetée par le résidu x. -/
abbrev root (x : ZMod r) : ℂ := ZMod.stdAddChar x

lemma root_add (x y : ZMod r) : root (x + y) = root x * root y :=
  AddChar.map_add_eq_mul _ _ _

@[simp] lemma root_zero : root (0 : ZMod r) = 1 :=
  AddChar.map_zero_eq_one _

lemma root_conj (x : ZMod r) : conj (root x) = root (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

lemma root_unit (x : ZMod r) : conj (root x) * root x = 1 := by
  rw [root_conj, ← root_add, neg_add_cancel, root_zero]

/-- Normalisation réelle positive, dans les scalaires complexes. -/
def scale (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

lemma scale_norm {n : ℕ} (hn : n ≠ 0) : (n : ℂ) * (conj (scale n) * scale n) = 1 := by
  have h : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [scale, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, h,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]

section Vectors

variable {I : Type*} [Fintype I]

/-- Somme des probabilités dans la base canonique. -/
def mass (v : I → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

lemma mass_complex (v : I → ℂ) :
    (mass v : ℂ) = star v ⬝ᵥ v := by
  simp only [mass, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, dotProduct, Pi.star_apply, Complex.star_def]

lemma mass_preserved [DecidableEq I] {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (v : I → ℂ) : mass (U *ᵥ v) = mass v := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    h, one_mulVec]

end Vectors

section Phase

variable {G : Type*} [Group G] {H : Subgroup G} [Fintype H]

/-- Coefficients du vecteur associé au caractère, prolongés par zéro hors de H. -/
def phaseVector (χ : H →* Circle) (x : G) : ℂ := by
  classical
  exact if hx : x ∈ H then scale (Fintype.card H) * ((χ ⟨x, hx⟩)⁻¹ : Circle) else 0

/-- Une translation à gauche sur l'état multiplie par χ(h), sans conjugaison.
Cette version lit le coefficient à l'indice de destination. -/
theorem phaseVector_left (χ : H →* Circle) (h : H) (x : G) :
    (χ h : ℂ) * phaseVector χ ((h : G) * x) = phaseVector χ x := by
  classical
  by_cases hx : x ∈ H
  · have hhx : (h : G) * x ∈ H := H.mul_mem h.prop hx
    simp only [phaseVector, dite_eq_left hx, dite_eq_left hhx]
    change (χ h : ℂ) * (scale (Fintype.card H) * ((χ (h * ⟨x, hx⟩))⁻¹ : Circle)) = _
    rw [map_mul, mul_inv, Circle.coe_mul, Circle.coe_inv, Circle.coe_inv]
    calc
      _ = ((χ h : ℂ) * (χ h : ℂ)⁻¹) * (scale (Fintype.card H) *
             (χ ⟨x, hx⟩ : ℂ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  · have hhx : (h : G) * x ∉ H := mt (H.mul_mem_cancel_left h.prop).mp hx
    simp [phaseVector, hx, hhx]

theorem phaseVector_eigen (χ : H →* Circle) (h : H) (x : G) :
    phaseVector χ ((h : G)⁻¹ * x) = (χ h : ℂ) * phaseVector χ x := by
  simpa only [mul_inv_cancel_left] using (phaseVector_left χ h ((h : G)⁻¹ * x)).symm

theorem phaseVector_mass [Fintype G] (χ : H →* Circle) :
    mass (phaseVector χ) = 1 := by
  classical
  apply Complex.ofReal_injective
  rw [mass_complex, Complex.ofReal_one]
  let d := scale (Fintype.card H)
  calc
    _ = ∑ x : G, if x ∈ H then conj d * d else 0 := by
      unfold dotProduct
      refine Fintype.sum_congr _ _ fun x => ?_
      by_cases hx : x ∈ H
      · let z := (χ ⟨x,hx⟩)⁻¹
        have h : conj (z : ℂ) * (z : ℂ) = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
        simp only [Pi.star_apply, Complex.star_def, phaseVector, dite_eq_left hx, ite_eq_left hx]
        change conj (d * (z : ℂ)) * (d * (z : ℂ)) = _
        rw [map_mul, mul_mul_mul_comm, h, mul_one]
      · simp [phaseVector, hx]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype (fun x : G => x ∈ H)]
      exact scale_norm (Fintype.card_pos (α := H)).ne'

end Phase

section Clock

variable {G : Type*} [Group G]

/-- Cocycle de l'horloge. Les exposants de départ et d'arrivée sont choisis
dans l'intervalle de 0 à r-1, même si les puissances de u ne sont pas r-périodiques. -/
def jump (u : G) (j k : ZMod r) : G := u ^ (j + k).val * (u ^ j.val)⁻¹

/-- Hors du dernier cran la translation est simplement u. -/
lemma jump_ordinary (u : G) (j : ZMod r) (hj : j.val + 1 < r) :
    jump u j 1 = u := by
  have he : (j + 1).val = j.val + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
      (ZMod.val_natCast_of_lt hj)
  rw [jump, he, pow_succ', mul_inv_cancel_right]

/-- Au dernier cran le mouvement inverse les r-1 pas précédents. -/
lemma jump_last (u : G) (j : ZMod r) (hj : j.val + 1 = r) :
    jump u j 1 = (u ^ (r - 1))⁻¹ := by
  have he : j + 1 = 0 := by
    calc
      _ = ((j.val + 1 : ℕ) : ZMod r) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      _ = 0 := by rw [hj, ZMod.natCast_self]
  have hv : r - 1 = j.val := by omega
  rw [jump, he, ZMod.val_zero, pow_zero, one_mul, hv]

omit [NeZero r] in
lemma jump_add (u : G) (j k l : ZMod r) :
    jump u (j + l) k * jump u j l = jump u j (k + l) := by
  simp only [jump, mul_assoc, inv_mul_cancel_left, add_assoc, add_comm l k]

def advance (u : G) (k : ZMod r) (s : ZMod r × G) : ZMod r × G :=
  (s.1 + k, jump u s.1 k * s.2)

omit [NeZero r] in
@[simp] lemma advance_zero (u : G) (s : ZMod r × G) : advance u 0 s = s := by
  simp [advance, jump]

omit [NeZero r] in
lemma advance_add (u : G) (k l : ZMod r) (s : ZMod r × G) :
    advance u k (advance u l s) = advance u (k + l) s := by
  simp only [advance, ← mul_assoc, jump_add, add_assoc, add_comm l k]

omit [NeZero r] in
lemma advance_injective (u : G) (k : ZMod r) : Function.Injective (advance u k) :=
  Function.LeftInverse.injective (g := advance u (-k)) fun s => by
    rw [advance_add, neg_add_cancel, advance_zero]

variable [DecidableEq G] [Fintype G]

/-- Matrice de k pas. Le résidu b incorpore le facteur de la clause de base. -/
def clock (u : G) (b k : ZMod r) : Matrix (ZMod r × G) (ZMod r × G) ℂ :=
  Matrix.of fun y x => if y = advance u k x then root (b*k) else 0

omit [Fintype G] in
@[simp] lemma clock_zero (u : G) (b : ZMod r) :
    clock u b 0 = 1 := by
  ext i j
  simp [clock, Matrix.one_apply]

lemma clock_add (u : G) (b k l : ZMod r) :
    clock u b k * clock u b l = clock u b (k+l) := by
  ext i j
  simp only [Matrix.mul_apply, clock, Matrix.of_apply, mul_ite, mul_zero,
    Fintype.sum_ite_eq', ite_mul, zero_mul, advance_add, mul_add, root_add]

/-- La matrice locale est unitaire. -/
theorem clock_unitary (u : G) (b k : ZMod r) :
    clock u b k ∈ unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hi : (clock u b k)ᴴ = clock u b (-k) := by
    ext i j
    have hh : j = advance u k i ↔ i = advance u (-k) j := by
      constructor
      · rintro rfl
        rw [advance_add, neg_add_cancel, advance_zero]
      · rintro rfl
        rw [advance_add, add_neg_cancel, advance_zero]
    simp only [Matrix.conjTranspose_apply, clock, Matrix.of_apply,
      Complex.star_def, apply_ite (conj : ℂ → ℂ), map_zero, hh, root_conj, mul_neg]
  change (clock u b k)ᴴ * clock u b k = 1
  rw [hi, clock_add, neg_add_cancel, clock_zero]

lemma clock_pow (u : G) (b : ZMod r) (n : ℕ) :
    clock u b 1 ^ n = clock u b (n : ZMod r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, clock_add, Nat.cast_succ]

/-- L'ordre divise r sur tout l'espace local, y compris hors synchronisation. -/
theorem clock_period (u : G) (b : ZMod r) :
    clock u b 1 ^ r = 1 := by
  rw [clock_pow, ZMod.natCast_self, clock_zero]

/-- Matrice de la mesure. L'indice de ligne est le couple (sortie, registre
résiduel). Elle applique la translation inverse contrôlée par l'horloge puis
la transformée de Fourier de signe positif. -/
def readout (u : G) (b : ZMod r) : Matrix (ZMod r × G) (ZMod r × G) ℂ :=
  Matrix.of fun y x =>
    if x.2 = u ^ x.1.val * y.2 then scale r * root ((y.1-b)*x.1) else 0

omit [Fintype G] in
lemma readout_shift (u : G) (b k : ZMod r) (y x : ZMod r × G) :
    readout u b y (advance u k x) * root (b*k) =
      root (y.1*k) * readout u b y x := by
  have he : jump u x.1 k * x.2 = u ^ (x.1+k).val * y.2 ↔
      x.2 = u ^ x.1.val * y.2 := by
    rw [jump, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul]
  simp only [readout, Matrix.of_apply, advance, he]
  split
  · rw [mul_assoc, ← root_add, mul_left_comm, ← root_add]
    congr 2
    ring
  · simp

theorem readout_diagonalizes (u : G) (b : ZMod r) :
    readout u b * clock u b 1 =
      Matrix.diagonal (fun y : ZMod r × G => root y.1) * readout u b := by
  ext y x
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [clock, Matrix.of_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']
  simpa only [mul_one] using readout_shift u b 1 y x

lemma fourier_rows (b z w : ZMod r) :
    (∑ j : ZMod r, (scale r * root ((z-b)*j)) * conj (scale r * root ((w-b)*j))) =
      if z = w then 1 else 0 := by
  calc
    _ = (conj (scale r) * scale r) * ∑ j : ZMod r, root (j * (z-w)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun j => ?_
      rw [map_mul, root_conj, mul_mul_mul_comm, ← root_add, mul_comm (scale r)]
      congr 2
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift (z - w) (ZMod.isPrimitive_stdAddChar r), ZMod.card]
      by_cases h : z = w
      · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h, mul_comm, scale_norm (NeZero.ne r)]
      · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h, Nat.cast_zero, mul_zero]

/-- Unitarité de la base de mesure, sans supposer r premier. -/
theorem readout_unitary (u : G) (b : ZMod r) :
    readout u b ∈ unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change readout u b * (readout u b)ᴴ = 1
  ext ⟨z,h⟩ ⟨w,h'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, readout, Matrix.of_apply,
    ite_mul, zero_mul, Fintype.sum_ite_eq', mul_right_inj, Prod.mk.injEq]
  by_cases hh : h = h'
  · simp only [hh, ite_true, and_true]
    exact fourier_rows b z w
  · simp [hh]

end Clock

section Tensor

variable {V : Player → Type*}

/-- Produit tensoriel des quatre matrices, dans la base des quatre registres. -/
def tensor (U : (i : Player) → Matrix (V i) (V i) ℂ) :
    Matrix ((i : Player) → V i) ((i : Player) → V i) ℂ :=
  Matrix.of fun y x => ∏ i : Player, U i (y i) (x i)

theorem tensor_star (U : (i : Player) → Matrix (V i) (V i) ℂ) :
    (tensor U)ᴴ = tensor (fun i => (U i)ᴴ) := by
  ext i j
  simp only [tensor, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_prod]

variable [∀ i, DecidableEq (V i)]

lemma tensor_ite (x y : (i : Player) → V i) (f : Player → ℂ) :
    (∏ i : Player, if x i = y i then f i else 0) = if x = y then ∏ i, f i else 0 := by
  by_cases h : x = y
  · simp [h]
  · have hh : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := hh
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma tensor_one :
    tensor (fun i : Player => (1 : Matrix (V i) (V i) ℂ)) = 1 := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.one_apply]
  simpa only [Finset.prod_const_one] using tensor_ite x y (fun _ => 1)

variable [∀ i, Fintype (V i)]

omit [∀ i, DecidableEq (V i)] in
theorem tensor_mul (U W : (i : Player) → Matrix (V i) (V i) ℂ) :
    tensor U * tensor W = tensor (fun i => U i * W i) := by
  ext y x
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Player) (z : V i) => U i (y i) z * W i z (x i))).symm

theorem tensor_unitary (U : (i : Player) → Matrix (V i) (V i) ℂ)
    (hU : ∀ i, U i ∈ unitaryGroup _ ℂ) : tensor U ∈ unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (tensor U)ᴴ * tensor U = 1
  have hh (i : Player) : (U i)ᴴ * U i = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU i)
  simp only [tensor_star, tensor_mul, hh, tensor_one]

omit [∀ i, Fintype (V i)] in
lemma tensor_diagonal (f : (i : Player) → V i → ℂ) :
    tensor (fun i => Matrix.diagonal (f i)) =
      Matrix.diagonal (fun x : (i : Player) → V i => ∏ i, f i (x i)) := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.diagonal_apply]
  exact tensor_ite x y (fun i => f i (x i))

end Tensor

lemma root_sum (f : Player → ZMod r) :
    (∏ i, root (f i)) = root (∑ i, f i) := by
  suffices ∀ s : Finset Player, (∏ i ∈ s, root (f i)) = root (∑ i ∈ s, f i) by
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, root_add]

/-- Les quatre horloges partagent une superposition uniforme des temps égaux. -/
def sync (j : Player → ZMod r) : ℂ :=
  if j = (fun _ => j 0) then scale r else 0

lemma sync_mass : mass (sync (r := r)) = 1 := by
  let diag : ZMod r ↪ (Player → ZMod r) :=
    ⟨fun a _ => a, fun a b h => congrFun h 0⟩
  have he : (Finset.univ.filter (fun j : Player → ZMod r => j = (fun _ => j 0))) =
      Finset.univ.map diag := by
    ext j
    rw [Finset.mem_filter, Finset.mem_map, and_iff_right (Finset.mem_univ _)]
    constructor
    · exact fun h => ⟨j 0, Finset.mem_univ _, h.symm⟩
    · rintro ⟨a, _, rfl⟩
      rfl
  apply Complex.ofReal_injective
  rw [mass_complex, Complex.ofReal_one]
  calc
    _ = ∑ j : Player → ZMod r, if j = (fun _ => j 0) then
          conj (scale r) * scale r else 0 := by
      unfold dotProduct
      refine Fintype.sum_congr _ _ fun j => ?_
      unfold sync
      simp only [Pi.star_apply, Complex.star_def]
      split <;> simp
    _ = 1 := by
      rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_map, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, scale_norm (NeZero.ne r)]

section Joint

variable {G : Player → Type*} [∀ i, Group (G i)]

/-- Base du produit physique, avec un registre d'horloge par joueur. -/
abbrev Basis (r : ℕ) (G : Player → Type*) := (i : Player) → ZMod r × G i

def separate : Basis r G ≃ (Player → ZMod r) × ((i : Player) → G i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun y := fun i => (y.1 i, y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

variable {H : Subgroup ((i : Player) → G i)} [Fintype H]

/-- État partagé, indépendant de la clause. -/
def shared (r : ℕ) [NeZero r] (χ : H →* Circle) (x : Basis r G) : ℂ :=
  sync (separate x).1 * phaseVector χ (separate x).2

variable [∀ i, Fintype (G i)]

theorem shared_mass (χ : H →* Circle) :
    mass (shared r χ) = 1 := by
  let f : (Player → ZMod r) × ((i : Player) → G i) → ℝ :=
    fun p => ‖sync p.1 * phaseVector χ p.2‖ ^ 2
  calc
    mass (shared r χ) = ∑ p, f p := Equiv.sum_comp separate f
    _ = mass (sync (r := r)) * mass (phaseVector χ) := by
      rw [Fintype.sum_prod_type, mass, mass, Finset.sum_mul]
      simp only [f, norm_mul, mul_pow, Finset.mul_sum]
    _ = 1 := by rw [sync_mass, phaseVector_mass, mul_one]

/-- Action des quatre horloges sur un indice de la base. -/
def shift (u : (i : Player) → G i) (x : Basis r G) : Basis r G :=
  fun i => advance (u i) 1 (x i)

omit [NeZero r] [∀ i, Fintype (G i)] in
lemma shift_injective (u : (i : Player) → G i) :
    Function.Injective (shift (r := r) u) := by
  intro x y he
  exact funext fun i => advance_injective (u i) 1 (congrFun he i)

omit [Fintype H] [∀ i, Fintype (G i)] in
lemma jump_character (χ : H →* Circle) (h : H) (z : ZMod r)
    (hχ : χ h = ZMod.toCircle z) (j : ZMod r) :
    χ (jump h j 1) = ZMod.toCircle z := by
  rw [jump, map_mul, map_inv, map_pow, map_pow, hχ, ← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  congr 1
  ring

omit [∀ i, Fintype (G i)] in
lemma shared_shift (χ : H →* Circle) (h : H) (a t : ZMod r)
    (hχ : χ h = ZMod.toCircle (t-a)) (x : Basis r G) :
    root t * shared r χ (shift h x) = root a * shared r χ x := by
  let j := (separate x).1
  let g := (separate x).2
  have hs : (separate (shift h x)).1 = fun i => j i + 1 := rfl
  by_cases hj : j = (fun _ => j 0)
  · let h' := jump h (j 0) 1
    have hg : (separate (shift h x)).2 = (h' : (i : Player) → G i) * g := by
      funext i
      change jump ((h : (i : Player) → G i) i) (j i) 1 * g i = _
      rw [show j i = j 0 from congrFun hj i]
      rfl
    have hs' : sync (separate (shift h x)).1 = sync j := by
      rw [hs, sync, sync, ite_eq_left hj, ite_eq_left]
      exact funext fun i => congrArg (· + 1) (show j i = j 0 from congrFun hj i)
    have hroot : root t = root a * (χ h' : ℂ) := by
      have hh' : χ h' = ZMod.toCircle (t-a) := jump_character χ h (t-a) hχ (j 0)
      rw [hh']
      change root t = root a * root (t-a)
      rw [← root_add, add_sub_cancel]
    rw [shared, shared, hg, hs', hroot]
    change root a * (χ h' : ℂ) * (sync j * phaseVector χ ((h' : (i : Player) → G i) * g)) =
      root a * (sync j * phaseVector χ g)
    rw [mul_assoc, mul_left_comm (χ h' : ℂ), phaseVector_left]
  · have hh : (fun i => j i + 1) ≠ (fun _ : Player => j 0 + 1) :=
      fun he => hj (funext fun i => add_right_cancel (congrFun he i))
    have hj' : sync j = 0 := ite_eq_right hj
    have hs' : sync (separate (shift h x)).1 = 0 := by
      rw [hs, sync, ite_eq_right hh]
    rw [shared, shared, hs']
    change root t * (0 * _) = root a * (sync j * _)
    rw [hj', zero_mul, zero_mul, mul_zero, mul_zero]

variable [∀ i, DecidableEq (G i)]

/-- Les quatre changements de base locaux. -/
def localRead (u : (i : Player) → G i) (b : Player → ZMod r) :=
  fun i => readout (u i) (b i)

/-- Les quatre opérateurs d'horloge locaux. -/
def localClock (u : (i : Player) → G i) (b : Player → ZMod r) :=
  fun i => clock (u i) (b i) 1

omit [∀ i, Fintype (G i)] in
lemma tensor_clock_entry (u : (i : Player) → G i) (b : Player → ZMod r)
    (y x : Basis r G) : tensor (localClock u b) y x =
    if y = shift u x then root (∑ i, b i) else 0 := by
  simp only [tensor, Matrix.of_apply, localClock, clock, mul_one]
  rw [← root_sum]
  exact tensor_ite y (shift u x) (fun i => root (b i))

/-- Le produit des quatre horloges agit sur l'état partagé avec la bonne
valeur propre, y compris au retour à zéro. -/
theorem tensor_clock_eigen (χ : H →* Circle) (h : H) (b : Player → ZMod r) (t : ZMod r)
    (hχ : χ h = ZMod.toCircle (t - ∑ i, b i)) :
    tensor (localClock h.val b) *ᵥ shared r χ = root t • shared r χ := by
  have hbij : Function.Bijective (shift (r := r) h.val) :=
    (Fintype.bijective_iff_injective_and_card (shift (G := G) (r := r) h)).mpr
      ⟨shift_injective (G := G) (r := r) h, rfl⟩
  funext y
  obtain ⟨x, rfl⟩ := hbij.surjective y
  simp only [Matrix.mulVec, dotProduct, tensor_clock_entry, (shift_injective h.val).eq_iff,
    ite_mul, zero_mul, Fintype.sum_ite_eq, Pi.smul_apply, smul_eq_mul]
  exact (shared_shift χ h _ t hχ x).symm

/-- La transformée produit diagonalise les quatre horloges simultanément. -/
theorem joint_diagonalization (u : (i : Player) → G i) (b : Player → ZMod r) :
    tensor (localRead u b) * tensor (localClock u b) =
      Matrix.diagonal (fun y : Basis r G => root (∑ i, (y i).1)) *
        tensor (localRead u b) := by
  have hd : Matrix.diagonal (fun y : Basis r G => root (∑ i, (y i).1)) =
      tensor (fun i => Matrix.diagonal (fun yi : ZMod r × G i => root yi.1)) := by
    rw [tensor_diagonal]
    simp only [root_sum]
  rw [hd, tensor_mul, tensor_mul]
  simp only [localRead, localClock, readout_diagonalizes]

/-- Aucune amplitude sur un résultat dont les quatre étiquettes ont somme
différente de la cible. -/
theorem wrong_amplitude_zero (χ : H →* Circle) (h : H) (b : Player → ZMod r) (t : ZMod r)
    (hχ : χ h = ZMod.toCircle (t - ∑ i, b i)) (y : Basis r G)
    (hy : (∑ i, (y i).1) ≠ t) :
    (tensor (localRead h.val b) *ᵥ shared r χ) y = 0 := by
  let R := tensor (localRead h.val b)
  have he := congrArg (fun v => R *ᵥ v) (tensor_clock_eigen χ h b t hχ)
  dsimp only [R] at he
  rw [Matrix.mulVec_mulVec, joint_diagonalization, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul] at he
  have he' := congrFun he y
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at he'
  exact (mul_eq_mul_right_iff.mp he').resolve_left (ZMod.injective_stdAddChar.ne hy)

/-- Probabilité de gagner selon la règle de Born. -/
def winProb (t : ZMod r) (v : Basis r G → ℂ) : ℝ :=
  ∑ y, if (∑ i, (y i).1) = t then ‖v y‖ ^ 2 else 0

/-- La mesure produit gagne chaque clause avec probabilité exactement un. -/
theorem clause_perfect (χ : H →* Circle) (h : H) (b : Player → ZMod r) (t : ZMod r)
    (hχ : χ h = ZMod.toCircle (t - ∑ i, b i)) :
    winProb t (tensor (localRead h.val b) *ᵥ shared r χ) = 1 := by
  let R := tensor (localRead h.val b)
  calc
    _ = mass (R *ᵥ shared r χ) := by
      unfold winProb mass
      refine Fintype.sum_congr _ _ fun y => ?_
      dsimp only [R]
      split
      · rfl
      · rename_i hbad
        simp [wrong_amplitude_zero χ h b t hχ y hbad]
    _ = _ := by
      have hR : R ∈ unitaryGroup _ ℂ :=
        tensor_unitary _ (fun i => readout_unitary _ _)
      rw [mass_preserved hR, shared_mass]

/-- Réalisation pour le jeu entier. L'état n'a pas d'argument question.
L'unitaire du joueur i n'a pour seul argument variable que sa question.
La cible de base est affectée au seul joueur 0. -/
theorem finite_strategy {E : Type*} {Q : Player → Type*}
    (q : (i : Player) → E → Q i) (letter : (i : Player) → Q i → G i)
    (t : E → ZMod r) (o : E) (χ : H →* Circle)
    (hm : ∀ e, (fun i => letter i (q i e)) ∈ H)
    (hχ : ∀ e, χ ⟨fun i => letter i (q i e), hm e⟩ = ZMod.toCircle (t e - t o)) :
    ∃ (v : Basis r G → ℂ)
      (U : (i : Player) → Q i → Matrix (ZMod r × G i) (ZMod r × G i) ℂ),
        mass v = 1 ∧ (∀ i x, U i x ∈ unitaryGroup _ ℂ) ∧
        ∀ e, winProb (t e) (tensor (fun i => U i (q i e)) *ᵥ v) = 1 := by
  let b := fun i : Player => if i = 0 then t o else 0
  have hb : ∑ i, b i = t o := by simp [b]
  refine ⟨shared r χ, fun i x => readout (letter i x) (b i), shared_mass χ,
    fun i x => readout_unitary _ _, fun e => ?_⟩
  let h : H := ⟨fun i => letter i (q i e), hm e⟩
  exact clause_perfect χ h b (t e) (by rw [hb] ; exact hχ e)

end Joint

section Projectors

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Relations d'une mesure projective discrète. -/
def IsPVM (P : ZMod r → Matrix I I ℂ) : Prop :=
  (∀ z, (P z)ᴴ = P z) ∧
  (∀ z w, P z * P w = if z = w then P z else 0) ∧
  ∑ z, P z = 1

/-- Filtre diagonal sur la valeur z d'une étiquette de sortie. -/
def mask (label : I → ZMod r) (z : ZMod r) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if label i = z then 1 else 0

omit [NeZero r] [Fintype I] in
lemma mask_star (label : I → ZMod r) (z : ZMod r) :
    (mask label z)ᴴ = mask label z := by
  rw [mask, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply]
  split <;> simp

omit [NeZero r] in
lemma mask_mul (label : I → ZMod r) (z w : ZMod r) :
    mask label z * mask label w = if z = w then mask label z else 0 := by
  unfold mask
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hw : z = w
  · subst w
    by_cases h : label i = z <;> simp [Matrix.diagonal_apply, h]
  · by_cases h : label i = z <;> simp [Matrix.diagonal_apply, h, hw]

omit [Fintype I] in
lemma mask_partition (label : I → ZMod r) : ∑ z, mask label z = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.sum_apply, mask, Matrix.one_apply, h]

omit [Fintype I] in
lemma mask_weighted (label : I → ZMod r) :
    ∑ z, root z • mask label z = Matrix.diagonal (fun i => root (label i)) := by
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.sum_apply, mask, h, smul_eq_mul, mul_ite]

/-- Projecteurs des résultats après le changement de base U. -/
def project (U : Matrix I I ℂ) (label : I → ZMod r) (z : ZMod r) : Matrix I I ℂ :=
  Uᴴ * mask label z * U

theorem project_pvm {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup _ ℂ)
    (label : I → ZMod r) : IsPVM (project U label) := by
  have h₁ : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h₂ : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨fun z => ?_, fun z w => ?_, ?_⟩
  · simp only [project, Matrix.conjTranspose_mul, mask_star,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · unfold project
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᴴ * _), h₁,
      Matrix.mul_one, Matrix.mul_assoc Uᴴ, mask_mul]
    split <;> simp
  · unfold project
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, mask_partition, Matrix.mul_one, h₂]

/-- Décomposition spectrale de l'horloge locale. -/
theorem clock_spectral {G : Type*} [Group G] [Fintype G] [DecidableEq G] (u : G) (b : ZMod r) :
    ∑ z, root z • project (readout u b) Prod.fst z = clock u b 1 := by
  let U := readout u b
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (readout_unitary u b)
  calc
    _ = Uᴴ * (∑ z, root z • mask (fun y : ZMod r × G => y.1) z) * U := by
      simp only [project, U, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [mask_weighted, Matrix.mul_assoc, ← readout_diagonalizes, ← Matrix.mul_assoc,
        hU, Matrix.one_mul]

end Projectors

section ProjectiveGame

variable {G : Player → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] {H : Subgroup ((i : Player) → G i)} [Fintype H]

lemma projected_wrong_zero (χ : H →* Circle) (h : H) (b : Player → ZMod r) (t : ZMod r)
    (hχ : χ h = ZMod.toCircle (t - ∑ i, b i)) (z : Player → ZMod r)
    (hz : (∑ i, z i) ≠ t) :
    tensor (fun i => project (localRead h.val b i) Prod.fst (z i)) *ᵥ shared r χ = 0 := by
  let R := localRead h.val b
  let D := fun i : Player => mask (Prod.fst : ZMod r × G i → ZMod r) (z i)
  have he : tensor D *ᵥ tensor R *ᵥ shared r χ = 0 := by
    funext y
    simp only [D, mask, tensor_diagonal, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hy : (fun i => (y i).1) = z
    · have hbad : (∑ i, (y i).1) ≠ t := by
        intro hh
        apply hz
        rw [← hy]
        exact hh
      rw [show (tensor R *ᵥ shared r χ) y = 0 from
          wrong_amplitude_zero χ h b t hχ y hbad, mul_zero]
    · have hh : ∃ i, (y i).1 ≠ z i := by
        by_contra! h'
        exact hy (funext h')
      obtain ⟨i,hi⟩ := hh
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
  change tensor (fun i => (R i)ᴴ * D i * R i) *ᵥ shared r χ = 0
  rw [← tensor_mul, ← tensor_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]

/-- Le produit de projecteurs associé à chaque sortie interdite annule le
vecteur d'état, pour toute question active. -/
theorem projective_strategy {E : Type*} {Q : Player → Type*}
    (q : (i : Player) → E → Q i) (letter : (i : Player) → Q i → G i)
    (t : E → ZMod r) (o : E) (χ : H →* Circle)
    (hm : ∀ e, (fun i => letter i (q i e)) ∈ H)
    (hχ : ∀ e, χ ⟨fun i => letter i (q i e), hm e⟩ = ZMod.toCircle (t e - t o)) :
    ∃ (v : Basis r G → ℂ)
      (P : (i : Player) → Q i → ZMod r → Matrix (ZMod r × G i) (ZMod r × G i) ℂ),
        mass v = 1 ∧ (∀ i x, IsPVM (P i x)) ∧
        ∀ e (z : Player → ZMod r), (∑ i, z i) ≠ t e →
          tensor (fun i => P i (q i e) (z i)) *ᵥ v = 0 := by
  let b := fun i : Player => if i = 0 then t o else 0
  have hb : ∑ i, b i = t o := by simp [b]
  refine ⟨shared r χ, fun i x => project (readout (letter i x) (b i)) Prod.fst, shared_mass χ,
    fun i x => project_pvm (readout_unitary _ _) _, fun e z hz => ?_⟩
  let h : H := ⟨fun i => letter i (q i e), hm e⟩
  exact projected_wrong_zero χ h b (t e) (by rw [hb] ; exact hχ e) z hz

end ProjectiveGame

open scoped InnerProductSpace

/-! ## Relations libres et sens nécessaire

Un booléen vrai désigne l'exposant +1, un booléen faux l'exposant -1.
Les mots sont écrits avant normalisation des questions de la clause de base.
Les opérateurs sont sur un espace préhilbertien complexe sans hypothèse de
dimension. Les calculs gardent une borne quantitative pour chaque mot fixé.
-/

section Words

variable {E A G : Type*} [Group G]

def signed (u : E → G) (a : E × Bool) : G := if a.2 then u a.1 else (u a.1)⁻¹

def evaluate (u : E → G) (w : List (E × Bool)) : G := (w.map (signed u)).prod

def charge (t : E → ZMod r) (a : E × Bool) : ZMod r := if a.2 then t a.1 else - t a.1

def total (t : E → ZMod r) (w : List (E × Bool)) : ZMod r := (w.map (charge t)).sum

lemma evaluate_cons (u : E → G) (a : E × Bool) (w : List (E × Bool)) :
    evaluate u (a :: w) = signed u a * evaluate u w := rfl

omit [NeZero r] in
lemma total_cons (t : E → ZMod r) (a : E × Bool) (w : List (E × Bool)) :
    total t (a :: w) = charge t a + total t w := rfl

lemma evaluate_mul (u v : E → G) (hc : ∀ e f, Commute (u e) (v f)) (w : List (E × Bool)) :
    evaluate (fun e => u e * v e) w = evaluate u w * evaluate v w := by
  induction w with
  | nil => simp [evaluate]
  | cons a w ih =>
    have h₁ : signed (fun e => u e * v e) a = signed u a * signed v a := by
      unfold signed
      split
      · rfl
      · exact (hc _ _).mul_inv
    have h₂ : Commute (signed v a) (evaluate u w) := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      have hh := (hc b.1 a.1).symm
      unfold signed
      split <;> split
      · exact hh
      · exact hh.inv_right
      · exact hh.inv_left
      · exact hh.inv_left.inv_right
    rw [evaluate_cons, evaluate_cons, evaluate_cons, ih, h₁, h₂.mul_mul_mul_comm]

lemma evaluate_of_free (q : E → A) (u : A → G) (w : List (E × Bool))
    (h : evaluate (fun e => FreeGroup.of (q e)) w = 1) :
    evaluate (fun e => u (q e)) w = 1 := by
  have hh := congrArg (FreeGroup.lift u) h
  rw [evaluate, map_list_prod, List.map_map, map_one] at hh
  have he : (FreeGroup.lift u) ∘ signed (fun e => FreeGroup.of (q e)) =
      signed (fun e => u (q e)) := by
    funext a
    simp only [Function.comp_apply, signed]
    split <;> simp
  rw [he] at hh
  exact hh

variable {Q : Player → Type*}

/-- Chaque lecture du mot est triviale dans le groupe libre des questions. -/
def Ordered (q : (i : Player) → E → Q i) (w : List (E × Bool)) : Prop :=
  ∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1

def four (f : Player → G) : G := (f 0 * f 1) * (f 2 * f 3)

/-- Seules les commutations entre lecteurs différents sont nécessaires. -/
lemma evaluate_ordered (q : (i : Player) → E → Q i) (U : (i : Player) → Q i → G)
    (hc : ∀ i j, i ≠ j → ∀ x y, Commute (U i x) (U j y))
    {w : List (E × Bool)} (hw : Ordered q w) :
    evaluate (fun e => four fun i => U i (q i e)) w = 1 := by
  let V := fun i e => U i (q i e)
  have he (i : Player) : evaluate (V i) w = 1 := evaluate_of_free (q i) (U i) w (hw i)
  have h (i j : Player) (hij : i ≠ j) (e f : E) : Commute (V i e) (V j f) :=
    hc i j hij _ _
  have hp : ∀ e f, Commute (V 0 e * V 1 e) (V 2 f * V 3 f) := fun e f =>
    ((h 0 2 (by decide) e f).mul_right (h 0 3 (by decide) e f)).mul_left
      ((h 1 2 (by decide) e f).mul_right (h 1 3 (by decide) e f))
  change evaluate (fun e => (V 0 e * V 1 e) * (V 2 e * V 3 e)) w = 1
  rw [evaluate_mul _ _ hp, evaluate_mul _ _ (h 0 1 (by decide)),
    evaluate_mul _ _ (h 2 3 (by decide)), he, he, he, he, one_mul, one_mul]

end Words

@[simp] lemma norm_root (x : ZMod r) : ‖root x‖ = 1 := Circle.norm_coe _

section Telescope

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma inverse_error (U : V ≃ₗᵢ[ℂ] V) (z : ZMod r) (v : V) :
    ‖U⁻¹ v - root (-z) • v‖ = ‖U v - root z • v‖ := by
  rw [← U.norm_map (U⁻¹ v - root (-z) • v), map_sub, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.apply_symm_apply, map_smul]
  calc
    _ = ‖root (-z) • (root z • v - U v)‖ := by
      rw [smul_sub, smul_smul, ← root_add, neg_add_cancel, root_zero, one_smul]
    _ = _ := by rw [norm_smul, norm_root, one_mul, norm_sub_rev]

/-- Télescopage pour une approximation sur le seul vecteur d'état.
Les autres facteurs agissent sur les termes d'erreur par isométrie. -/
theorem telescope (U : E → (V ≃ₗᵢ[ℂ] V)) (t : E → ZMod r) (v : V)
    (δ : ℝ) (hδ : ∀ e, ‖U e v - root (t e) • v‖ ≤ δ) (w : List (E × Bool)) :
    ‖evaluate U w v - root (total t w) • v‖ ≤ w.length * δ := by
  induction w with
  | nil => simp [evaluate, total]
  | cons a w ih =>
    let T := signed U a
    let W := evaluate U w
    let z := charge t a
    let s := total t w
    have ha : ‖T v - root z • v‖ ≤ δ := by
      unfold T z signed charge
      split
      · exact hδ _
      · rw [inverse_error]
        exact hδ _
    rw [evaluate_cons, total_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    change ‖T (W v) - root (z + s) • v‖ ≤ _
    have he : T (W v) - root (z+s) • v =
        T (W v - root s • v) + root s • (T v - root z • v) := by
      rw [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_smul,
        mul_comm (root s), root_add]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [T.norm_map, norm_smul, norm_root, one_mul]
    exact add_le_add ih ha

theorem ordered_bound {Q : Player → Type*}
    (q : (i : Player) → E → Q i) (U : (i : Player) → Q i → (V ≃ₗᵢ[ℂ] V))
    (hc : ∀ i j, i ≠ j → ∀ x y, Commute (U i x) (U j y))
    (t : E → ZMod r) (v : V) (hv : ‖v‖ = 1)
    (δ : ℝ) (hδ : ∀ e, ‖(four fun i => U i (q i e)) v - root (t e) • v‖ ≤ δ)
    {w : List (E × Bool)} (hw : Ordered q w) :
    ‖1 - root (total t w)‖ ≤ w.length * δ := by
  have hh := telescope _ t v δ hδ w
  rw [evaluate_ordered q U hc hw, LinearIsometryEquiv.coe_one, id_eq] at hh
  rw [← mul_one ‖1 - root (total t w)‖, ← hv, ← norm_smul, sub_smul, one_smul]
  exact hh

end Telescope

section OperatorPVM

variable {V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Mesure projective à nombre fini d'issues sur un espace préhilbertien. -/
structure Projections (P : I → Module.End ℂ V) : Prop where
  adj : ∀ i x y, ⟪P i x, y⟫_ℂ = ⟪x, P i y⟫_ℂ
  pair : ∀ i j, P i * P j = if i = j then P i else 0
  unit : ∑ i, P i = 1

variable {P : I → Module.End ℂ V} {Q : J → Module.End ℂ V}

def joint (P : I → Module.End ℂ V) (Q : J → Module.End ℂ V) (s : I × J) :
    Module.End ℂ V := P s.1 * Q s.2

lemma Projections.joint_of_commute (hP : Projections P) (hQ : Projections Q)
    (hc : ∀ i j, Commute (P i) (Q j)) : Projections (joint P Q) where
  adj s x y := by
    rw [joint, Module.End.mul_apply, hP.adj, hQ.adj, ← Module.End.mul_apply,
      (hc _ _).symm.eq]
  pair a b := by
    rw [joint, joint, (hc _ _).symm.mul_mul_mul_comm, hP.pair, hQ.pair]
    by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;>
      simp [Prod.ext_iff, h, k]
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [joint, ← Finset.mul_sum, hQ.unit, mul_one, hP.unit]

def weighted (P : I → Module.End ℂ V) (f : I → ℂ) : Module.End ℂ V :=
  ∑ i, f i • P i

lemma Projections.weighted_one (hP : Projections P) :
    weighted P (fun _ => 1) = 1 := by simp [weighted, hP.unit]

lemma Projections.weighted_mul (hP : Projections P) (f g : I → ℂ) :
    weighted P f * weighted P g = weighted P (fun i => f i * g i) := by
  unfold weighted
  rw [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, mul_smul_comm, hP.pair, ite_eq_left rfl, smul_smul]
  · intro j _ hj
    rw [smul_mul_assoc, mul_smul_comm, hP.pair, ite_eq_right (Ne.symm hj),
      smul_zero, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [DecidableEq I] [DecidableEq J] in
lemma weighted_joint (P : I → Module.End ℂ V) (Q : J → Module.End ℂ V) (f : I → ℂ) (g : J → ℂ) :
    weighted P f * weighted Q g = weighted (joint P Q) (fun s => f s.1 * g s.2) := by
  unfold weighted
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rfl

omit [DecidableEq I] [DecidableEq J] in
lemma weighted_commute (hc : ∀ i j, Commute (P i) (Q j)) (f : I → ℂ) (g : J → ℂ) :
    Commute (weighted P f) (weighted Q g) := by
  show weighted P f * weighted Q g = weighted Q g * weighted P f
  rw [weighted_joint, weighted_joint]
  simp only [weighted, Fintype.sum_prod_type, joint]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i => by
    rw [(hc i j).eq, mul_comm (f i)]

/-- Identité de Pythagore avec des coefficients quelconques. -/
lemma Projections.norm_weighted (hP : Projections P) (f : I → ℂ) (v : V) :
    ‖weighted P f v‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 * ‖P i v‖ ^ 2 := by
  have he : weighted P f v = ∑ i, f i • P i v := by
    simp only [weighted, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [he, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq, norm_smul, mul_pow]
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hP.adj, ← Module.End.mul_apply, hP.pair,
      ite_eq_right (Ne.symm hj)]
    simp
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma Projections.total_mass (hP : Projections P) (v : V) :
    ∑ i, ‖P i v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [hP.weighted_one, Module.End.one_apply, norm_one, one_pow, one_mul] using
    (hP.norm_weighted (fun _ => 1) v).symm

/-- Unitaire d'une mesure pondérée par un caractère. -/
def Projections.unitary (hP : Projections P) (z : I → ZMod r) : V ≃ₗᵢ[ℂ] V where
  toLinearMap := weighted P (fun i => root (z i))
  invFun := weighted P (fun i => root (-z i))
  left_inv x := by
    change weighted P _ (weighted P _ x) = _
    rw [← Module.End.mul_apply, hP.weighted_mul]
    simp only [← root_add, neg_add_cancel, root_zero, hP.weighted_one, Module.End.one_apply]
  right_inv x := by
    change weighted P _ (weighted P _ x) = _
    rw [← Module.End.mul_apply, hP.weighted_mul]
    simp only [← root_add, add_neg_cancel, root_zero, hP.weighted_one, Module.End.one_apply]
  norm_map' x := by
    change ‖weighted P _ x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hP.norm_weighted]
    simp only [norm_root, one_pow, one_mul, hP.total_mass]

lemma Projections.unitary_apply (hP : Projections P) (z : I → ZMod r) (v : V) :
    hP.unitary z v = weighted P (fun i => root (z i)) v := rfl

lemma Projections.unitary_commute (hP : Projections P) (hQ : Projections Q)
    (hc : ∀ i j, Commute (P i) (Q j)) (s : I → ZMod r) (t : J → ZMod r) :
    Commute (hP.unitary s) (hQ.unitary t) := by
  apply LinearIsometryEquiv.ext
  intro v
  exact congrArg (fun M : Module.End ℂ V => M v)
    (weighted_commute hc (fun i => root (s i)) (fun j => root (t j))).eq

/-- Probabilité des sorties interdites, pour un vecteur unitaire. -/
def losingMass (P : I → Module.End ℂ V) (z : I → ZMod r) (t : ZMod r) (v : V) : ℝ :=
  ∑ i, if z i = t then 0 else ‖P i v‖ ^ 2

omit [NeZero r] [DecidableEq I] in
lemma losingMass_nonneg (P : I → Module.End ℂ V) (z : I → ZMod r) (t : ZMod r) (v : V) :
    0 ≤ losingMass P z t v := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- Estimation de l'erreur quadratique sur le vecteur d'état. -/
lemma Projections.sq_error (hP : Projections P) (z : I → ZMod r) (t : ZMod r) (v : V) :
    ‖weighted P (fun i => root (z i)) v - root t • v‖ ^ 2 ≤ 4 * losingMass P z t v := by
  have he : weighted P (fun i => root (z i)) v - root t • v =
      weighted P (fun i => root (z i) - root t) v := by
    have hc : weighted P (fun _ => root t) = root t • (1 : Module.End ℂ V) := by
      rw [weighted, ← Finset.smul_sum, hP.unit]
    have hs : weighted P (fun i => root (z i) - root t) =
        weighted P (fun i => root (z i)) - weighted P (fun _ => root t) := by
      simp only [weighted, sub_smul, Finset.sum_sub_distrib]
    rw [hs, hc, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [he, hP.norm_weighted, losingMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : z i = t
  · simp [h]
  · rw [ite_eq_right h]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₁ := norm_sub_le (root (z i)) (root t)
    rw [norm_root, norm_root] at h₁
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (by norm_num)

end OperatorPVM

section Commuting

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {Q : Player → Type*}

/-- Modèle commutant. Le support et les cibles restent extérieurs pour
permettre de réutiliser les mêmes opérateurs sur toutes les clauses. -/
structure Commuting (r : ℕ) [NeZero r] (Q : Player → Type*) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  v : V
  norm : ‖v‖ = 1
  P : (i : Player) → Q i → ZMod r → Module.End ℂ V
  pvm : ∀ i x, Projections (P i x)
  cross : ∀ i j, i ≠ j → ∀ x y z w, Commute (P i x z) (P j y w)

abbrev Answers (r : ℕ) := (ZMod r × ZMod r) × (ZMod r × ZMod r)

def answerTotal (z : Answers r) : ZMod r := (z.1.1 + z.1.2) + (z.2.1 + z.2.2)

namespace Commuting

variable (M : Commuting r Q V) (q : (i : Player) → E → Q i) (t : E → ZMod r)

def U (i : Player) (x : Q i) : V ≃ₗᵢ[ℂ] V := (M.pvm i x).unitary id

def clause (e : E) : Answers r → Module.End ℂ V :=
  joint (joint (M.P 0 (q 0 e)) (M.P 1 (q 1 e))) (joint (M.P 2 (q 2 e)) (M.P 3 (q 3 e)))

lemma clause_pvm (e : E) : Projections (M.clause q e) := by
  let hc := fun (i j : Player) (h : i ≠ j) => M.cross i j h (q i e) (q j e)
  apply Projections.joint_of_commute
  · exact (M.pvm _ _).joint_of_commute (M.pvm _ _) (hc 0 1 (by decide))
  · exact (M.pvm _ _).joint_of_commute (M.pvm _ _) (hc 2 3 (by decide))
  · intro a b
    exact ((hc 0 2 (by decide) a.1 b.1).mul_right
             (hc 0 3 (by decide) a.1 b.2)).mul_left
          ((hc 1 2 (by decide) a.2 b.1).mul_right
             (hc 1 3 (by decide) a.2 b.2))

lemma U_commute (i j : Player) (hij : i ≠ j) (x : Q i) (y : Q j) :
    Commute (M.U i x) (M.U j y) :=
  (M.pvm i x).unitary_commute (M.pvm j y) (M.cross i j hij x y) id id

lemma clause_unitary (e : E) :
    (four fun i => M.U i (q i e)) M.v =
      weighted (M.clause q e) (fun z => root (answerTotal z)) M.v := by
  let B := fun i : Player => weighted (M.P i (q i e)) root
  change ((B 0 * B 1) * (B 2 * B 3)) M.v = _
  simp only [B, weighted_joint, ← root_add]
  rfl

def loss (e : E) : ℝ := losingMass (M.clause q e) answerTotal (t e) M.v

lemma loss_nonneg (e : E) : 0 ≤ M.loss q t e := losingMass_nonneg _ _ _ _

lemma clause_error (e : E) :
    ‖(four fun i => M.U i (q i e)) M.v - root (t e) • M.v‖ ^ 2 ≤ 4 * M.loss q t e := by
  rw [M.clause_unitary]
  exact (M.clause_pvm q e).sq_error answerTotal (t e) M.v

variable [Fintype E] (p : E → ℝ)

def gameLoss : ℝ := ∑ e, p e * M.loss q t e

lemma gameLoss_nonneg {b : ℝ} (hb : 0 < b) (hp : ∀ e, b ≤ p e) :
    0 ≤ M.gameLoss q t p :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hb.le.trans (hp e)) (M.loss_nonneg q t e)

/-- Marge quantitative pour un mot d'annulation. Le poids minimal b suffit.
La loi peut être une famille de poids positifs, sans imposer leur somme. -/
theorem ordered_gap {b : ℝ} (hb : 0 < b) (hp : ∀ e, b ≤ p e)
    {w : List (E × Bool)} (hw : Ordered q w) :
    b * ‖1 - root (total t w)‖ ^ 2 ≤ 4 * (w.length : ℝ)^2 * M.gameLoss q t p := by
  have hnn := M.gameLoss_nonneg q t p hb hp
  have h₀ : 0 ≤ 4 * M.gameLoss q t p / b := by positivity
  have he (e : E) : ‖(four fun i => M.U i (q i e)) M.v - root (t e) • M.v‖ ≤
      Real.sqrt (4 * M.gameLoss q t p / b) := by
    have hh : b * M.loss q t e ≤ M.gameLoss q t p := by
      apply (mul_le_mul_of_nonneg_right (hp e) (M.loss_nonneg q t e)).trans
      exact Finset.single_le_sum (f := fun a => p a * M.loss q t a)
        (fun a _ => mul_nonneg (hb.le.trans (hp a)) (M.loss_nonneg q t a)) (Finset.mem_univ e)
    apply Real.le_sqrt_of_sq_le
    apply (M.clause_error q t e).trans
    rw [le_div_iff₀ hb, mul_assoc, mul_comm (M.loss q t e)]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have ht := ordered_bound q M.U M.U_commute t M.v M.norm _ he hw
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hb.le).trans
  rw [mul_pow, Real.sq_sqrt h₀]
  apply le_of_eq
  field_simp

end Commuting

end Commuting

universe u

/-- Nécessité pour une valeur définie par supremum. L'espace et les
projecteurs peuvent changer avec la précision. Il suffit que toutes les
clauses listées aient un poids strictement positif. -/
theorem ordered_necessary {E : Type*} [Fintype E] [Nonempty E] {Q : Player → Type*}
    (q : (i : Player) → E → Q i) (t : E → ZMod r) (p : E → ℝ)
    (hp : ∀ e, 0 < p e)
    (hsup : ∀ ε : ℝ, 0 < ε → ∃ (V : Type u) (_ : NormedAddCommGroup V)
      (_ : InnerProductSpace ℂ V) (M : Commuting r Q V), M.gameLoss q t p < ε)
    {w : List (E × Bool)} (hw : Ordered q w) :
    total t w = 0 := by
  obtain ⟨e, _, hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have hb : ∀ f, p e ≤ p f := fun f => hmin f (Finset.mem_univ _)
  by_contra ht
  have hr : (1 : ℂ) ≠ root (total t w) := by
    rw [← root_zero (r := r)]
    exact ZMod.injective_stdAddChar.ne (Ne.symm ht)
  let a := p e * ‖1 - root (total t w)‖ ^ 2
  let d := 4 * (w.length : ℝ)^2
  have ha : 0 < a := mul_pos (hp e) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hr)) _)
  have hd : 0 < d + 1 := by unfold d ; positivity
  obtain ⟨V, n, ip, M, hM⟩ := hsup _ (div_pos ha hd)
  have hg : a ≤ d * M.gameLoss q t p := M.ordered_gap q t p (hp e) hb hw
  have hn := M.gameLoss_nonneg q t p (hp e) hb
  have hh := (lt_div_iff₀ hd).mp hM
  linarith
section FreeBridge

variable {E G : Type*} [Group G] {r : ℕ} [NeZero r]

lemma lift_evaluate (g : E → G) (w : List (E × Bool)) :
    FreeGroup.lift g (FreeGroup.mk w) = evaluate g w := by
  have he : (fun x : E × Bool => cond x.2 (g x.1) (g x.1)⁻¹) = signed g := by
    funext x
    cases x with
    | mk e b => cases b <;> rfl
  rw [FreeGroup.lift_mk, he]
  rfl

omit [NeZero r] in
lemma lift_total (t : E → ZMod r) (w : List (E × Bool)) :
    FreeGroup.lift (fun e => Multiplicative.ofAdd (t e)) (FreeGroup.mk w) =
      Multiplicative.ofAdd (total t w) := by
  rw [lift_evaluate]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evaluate_cons, total_cons, ih]
    unfold signed charge
    split <;> rfl

theorem free_necessary [Fintype E] [Nonempty E] {Q : Player → Type*}
    (q : (i : Player) → E → Q i) (t : E → ZMod r) (p : E → ℝ)
    (hp : ∀ e, 0 < p e)
    (hsup : ∀ ε : ℝ, 0 < ε → ∃ (V : Type u) (_ : NormedAddCommGroup V)
      (_ : InnerProductSpace ℂ V) (M : Commuting r Q V), M.gameLoss q t p < ε) :
    ∀ w : FreeGroup E, (∀ i, FreeGroup.map (q i) w = 1) →
      FreeGroup.lift (fun e => Multiplicative.ofAdd (t e)) w = 1 := by
  intro w
  refine Quot.inductionOn w ?_
  intro v hv
  have h : Ordered q v := by
    intro i
    rw [← lift_evaluate]
    simpa only [FreeGroup.map_eq_lift, Function.comp_def, FreeGroup.quot_mk_eq_mk] using hv i
  rw [FreeGroup.quot_mk_eq_mk, lift_total, ordered_necessary q t p hp hsup h]
  rfl

end FreeBridge

section CharacterBridge

variable {E G : Type*} [Group G] {r : ℕ} [NeZero r]

/-- Le caractère est obtenu en factorisant d'abord la cible dans le groupe
cyclique, puis en appliquant son caractère primitif. -/
theorem character_of_relations (g : E → G) (t : E → ZMod r)
    (h : (FreeGroup.lift g).ker ≤
      (FreeGroup.lift (fun e => Multiplicative.ofAdd (t e))).ker) :
    ∃ χ : (FreeGroup.lift g).range →* Circle,
      (∀ e, χ ((FreeGroup.lift g).rangeRestrict (FreeGroup.of e)) = ZMod.toCircle (t e)) ∧
      ∀ x, χ x ^ r = 1 := by
  let ρ := FreeGroup.lift g
  let θ := FreeGroup.lift fun e => Multiplicative.ofAdd (t e)
  let f := ρ.rangeRestrict
  have hk : f.ker ≤ θ.ker := by
    intro x hx
    apply h
    apply MonoidHom.mem_ker.mpr
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  let η := f.liftOfSurjective ρ.rangeRestrict_surjective ⟨θ,hk⟩
  have he (x : FreeGroup E) : η (f x) = θ x :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ρ.rangeRestrict_surjective)
      ⟨θ,hk⟩ x
  refine ⟨ZMod.toCircle.toMonoidHom.comp η, fun e => ?_, fun x => ?_⟩
  · change ZMod.toCircle (η (f (FreeGroup.of e))).toAdd = _
    rw [he, show θ (FreeGroup.of e) = _ from FreeGroup.lift_apply_of]
    rfl
  · change ZMod.toCircle (η x).toAdd ^ r = _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]

open ClassTwo in
theorem finite_data {d : Player → ℕ} (g : E → Columns d ℤ) (t : E → ZMod r)
    (h : (FreeGroup.lift g).ker ≤
      (FreeGroup.lift (fun e => Multiplicative.ofAdd (t e))).ker) :
    ∃ m : ℕ, 0 < m ∧ ∃ (H : Subgroup (Columns d (ZMod m))) (χ : H →* Circle)
      (hm : ∀ e, ClassTwo.reduce d m (g e) ∈ H),
      ∀ e, χ ⟨ClassTwo.reduce d m (g e), hm e⟩ = ZMod.toCircle (t e) := by
  obtain ⟨η, he, hη⟩ := character_of_relations g t h
  obtain ⟨m, hm, χ, hχ⟩ := exists_finite_character (NeZero.pos r) η hη
  let ρ := FreeGroup.lift g
  let H := ρ.range.map (ClassTwo.reduce d m)
  let x := fun e => ρ.rangeRestrict (FreeGroup.of e)
  have hx (e : E) : (x e).val = g e := FreeGroup.lift_apply_of
  have hg (e : E) : ClassTwo.reduce d m (g e) ∈ H :=
    ⟨(x e).val, (x e).property, by rw [hx]⟩
  refine ⟨m, hm, H, χ, hg, fun e => ?_⟩
  have hs : (⟨ClassTwo.reduce d m (g e), hg e⟩ : H) =
      (ClassTwo.reduce d m).subgroupMap ρ.range (x e) := by
    apply Subtype.ext
    exact congrArg (ClassTwo.reduce d m) (hx e).symm
  rw [hs, hχ]
  exact he e

end CharacterBridge

section Communication

variable {E : Type*} {Q G : Player → Type*} [∀ i, Group (G i)] {r : ℕ} [NeZero r]

/-- Un message par joueur. Sa taille est bornée dès que le groupe est fini. -/
def sendProduct (letter : (i : Player) → Q i → G i) (i : Player) (x : List (Q i)) : G i :=
  (x.map (letter i)).prod

/-- La longueur est publique. Le décodeur ne reçoit que les quatre messages
et la longueur. La preuve conserve le terme n fois la cible de base. -/
theorem exact_protocol (q : (i : Player) → E → Q i) (letter : (i : Player) → Q i → G i)
    (t : E → ZMod r) (o : E) {H : Subgroup ((i : Player) → G i)} (χ : H →* Circle)
    (hm : ∀ e, (fun i => letter i (q i e)) ∈ H)
    (hχ : ∀ e, χ ⟨fun i => letter i (q i e), hm e⟩ = ZMod.toCircle (t e - t o)) :
    ∃ D : ℕ → ((i : Player) → G i) → ZMod r, ∀ w : List E,
      D w.length (fun i => sendProduct letter i (w.map (q i))) = (w.map t).sum := by
  classical
  let v := fun w : List E => fun i => sendProduct letter i (w.map (q i))
  have law (w : List E) : ∃ x : H, x.val = v w ∧
      χ x = ZMod.toCircle ((w.map t).sum - w.length • t o) := by
    induction w with
    | nil =>
      refine ⟨1, rfl, ?_⟩
      simp
    | cons e w ih =>
      obtain ⟨x, hx, hc⟩ := ih
      let g : H := ⟨fun i => letter i (q i e), hm e⟩
      refine ⟨g*x, ?_, ?_⟩
      · rw [Subgroup.coe_mul, hx]
        rfl
      · rw [map_mul, hc, show χ g = _ from hχ e, ← AddChar.map_add_eq_mul, List.map_cons,
          List.sum_cons, List.length_cons, succ_nsmul]
        congr 1
        abel
  let read := Function.invFun (ZMod.toCircle (N := r))
  have hinv : Function.LeftInverse read ZMod.toCircle :=
    Function.leftInverse_invFun ZMod.injective_toCircle
  refine ⟨fun n x => if h : x ∈ H then read (χ ⟨x,h⟩) + n • t o else 0, fun w => ?_⟩
  obtain ⟨x, hx, hc⟩ := law w
  change (if h : v w ∈ H then read (χ ⟨v w,h⟩) + w.length • t o else 0) = _
  rw [← hx, dite_eq_left x.property]
  change read (χ x) + w.length • t o = _
  rw [hc, hinv _, sub_add_cancel]

end Communication

section Formulations

variable {E : Type*} {Q : Player → Type*} {r : ℕ} [NeZero r]

/-- Une stratégie projective parfaite en dimension finie, avec des bases
arbitraires et une base par lecteur. -/
def TensorPerfect (q : (i : Player) → E → Q i) (t : E → ZMod r) : Prop :=
  ∃ (I : Player → Type) (_ : ∀ i, Fintype (I i)) (_ : ∀ i, DecidableEq (I i))
    (v : ((i : Player) → I i) → ℂ) (P : (i : Player) → Q i → ZMod r → Matrix (I i) (I i) ℂ),
    mass v = 1 ∧ (∀ i x, IsPVM (P i x)) ∧ ∀ e (z : Player → ZMod r), (∑ i, z i) ≠ t e →
      tensor (fun i => P i (q i e) (z i)) *ᵥ v = 0

/-- Protocole simultané déterministe à alphabets de messages finis fixes. -/
def FiniteProtocol (q : (i : Player) → E → Q i) (t : E → ZMod r) : Prop :=
  ∃ (M : Player → Type) (_ : ∀ i, Fintype (M i))
    (send : (i : Player) → List (Q i) → M i) (D : ℕ → ((i : Player) → M i) → ZMod r),
    ∀ w : List E, D w.length (fun i => send i (w.map (q i))) = (w.map t).sum

open ClassTwo in
/-- Les relations de classe deux suffisent simultanément au protocole et
à la stratégie physique. Le contrat explicite est l'inclusion des noyaux. -/
theorem strategy_of_relations {d : Player → ℕ}
    (q : (i : Player) → E → Q i) (letter : (i : Player) → Q i → Cell (d i) ℤ)
    (t : E → ZMod r) (o : E)
    (h : (FreeGroup.lift (fun e => fun i => letter i (q i e))).ker ≤
      (FreeGroup.lift (fun e => Multiplicative.ofAdd (t e - t o))).ker) :
    TensorPerfect q t ∧ FiniteProtocol q t := by
  classical
  obtain ⟨m, hm, H, χ, hg, hχ⟩ :=
    finite_data (fun e => fun i => letter i (q i e)) (fun e => t e - t o) h
  let _ : NeZero m := ⟨hm.ne'⟩
  let G := fun i : Player => Cell (d i) (ZMod m)
  let L : (i : Player) → Q i → G i := fun i x => Cell.reduce (d i) m (letter i x)
  constructor
  · exact ⟨fun i => ZMod r × G i, fun _ => inferInstance, fun _ => inferInstance,
      projective_strategy q L t o χ hg hχ⟩
  · exact ⟨G, fun _ => inferInstance, sendProduct L, exact_protocol q L t o χ hg hχ⟩

end Formulations

/-! ## Passage indépendant du modèle tensoriel au modèle commutant

Les quatre bases locales peuvent être quelconques. Les preuves de cette section
n'utilisent ni le groupe des colonnes ni le caractère.
-/

section Promote

variable {I : Player → Type*} [∀ i, DecidableEq (I i)]

def insertAt (I : Player → Type*) [∀ i, DecidableEq (I i)] (i : Player)
    (X : Matrix (I i) (I i) ℂ) : (j : Player) → Matrix (I j) (I j) ℂ :=
  Function.update (fun j => (1 : Matrix (I j) (I j) ℂ)) i X

def promote (I : Player → Type*) [∀ i, DecidableEq (I i)] (i : Player)
    (X : Matrix (I i) (I i) ℂ) := tensor (insertAt I i X)

lemma promote_entry (i : Player) (X : Matrix (I i) (I i) ℂ)
    (y x : (j : Player) → I j) :
    promote I i X y x = X (y i) (x i) *
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix (I j) (I j) ℂ) (y j) (x j) := by
  rw [promote, tensor, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [insertAt, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma promote_zero (i : Player) : promote I i 0 = 0 := by
  ext x y
  rw [promote_entry, Matrix.zero_apply, zero_mul, Matrix.zero_apply]

lemma promote_one (i : Player) : promote I i 1 = 1 := by
  rw [promote, ← tensor_one]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [insertAt]
  · simp [insertAt, Function.update_of_ne h]

lemma promote_sum {K : Type*} [Fintype K] (i : Player) (f : K → Matrix (I i) (I i) ℂ) :
    promote I i (∑ k, f k) = ∑ k, promote I i (f k) := by
  ext x y
  simp only [promote_entry, Matrix.sum_apply, Finset.sum_mul]

lemma promote_star (i : Player) (X : Matrix (I i) (I i) ℂ) :
    (promote I i X)ᴴ = promote I i Xᴴ := by
  rw [promote, promote, tensor_star]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [insertAt]
  · simp [insertAt, Function.update_of_ne h]

variable [∀ i, Fintype (I i)]

lemma promote_mul (i : Player) (X Y : Matrix (I i) (I i) ℂ) :
    promote I i X * promote I i Y = promote I i (X*Y) := by
  rw [promote, promote, promote, tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [insertAt]
  · simp [insertAt, Function.update_of_ne h]

lemma promote_commute {i j : Player} (h : i ≠ j)
    (X : Matrix (I i) (I i) ℂ) (Y : Matrix (I j) (I j) ℂ) :
    Commute (promote I i X) (promote I j Y) := by
  show promote I i X * promote I j Y = promote I j Y * promote I i X
  rw [promote, promote, tensor_mul, tensor_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [insertAt, Function.update_of_ne h]
  · simp [insertAt, Function.update_of_ne hi]

lemma promote_all (f : (i : Player) → Matrix (I i) (I i) ℂ) :
    (promote I 0 (f 0) * promote I 1 (f 1)) * (promote I 2 (f 2) * promote I 3 (f 3)) =
      tensor f := by
  simp only [promote, tensor_mul]
  congr 1
  funext j
  fin_cases j <;> simp [insertAt]

end Promote

section MatrixOperator

variable {J : Type*} [Fintype J] [DecidableEq J]

def op (X : Matrix J J ℂ) : Module.End ℂ (EuclideanSpace ℂ J) :=
  Matrix.toLpLin 2 2 X

lemma op_apply (X : Matrix J J ℂ) (v : EuclideanSpace ℂ J) :
    op X v = WithLp.toLp 2 (X *ᵥ v.ofLp) := Matrix.toLpLin_apply 2 2 X v

lemma op_mul (X Y : Matrix J J ℂ) : op (X*Y) = op X * op Y :=
  Matrix.toLpLin_mul 2 2 2 _ _

lemma op_one : op (1 : Matrix J J ℂ) = 1 := Matrix.toLpLin_one 2

lemma op_zero : op (0 : Matrix J J ℂ) = 0 := map_zero (Matrix.toLpLin 2 2)

lemma op_sum {K : Type*} [Fintype K] (f : K → Matrix J J ℂ) :
    op (∑ k, f k) = ∑ k, op (f k) := map_sum (Matrix.toLpLin 2 2) _ _

lemma op_selfadjoint {X : Matrix J J ℂ} (h : Xᴴ = X) (x y : EuclideanSpace ℂ J) :
    ⟪op X x, y⟫_ℂ = ⟪x, op X y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    op_apply, op_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.star_mulVec,
    h, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

end MatrixOperator

section ProjectiveEmbedding

variable {I : Player → Type*} [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
  {E : Type*} [Fintype E] {Q : Player → Type*} {r : ℕ} [NeZero r]

theorem promote_pvm (i : Player) {P : ZMod r → Matrix (I i) (I i) ℂ} (hP : IsPVM P) :
    Projections (fun z => op (promote I i (P z))) := by
  refine ⟨fun z => ?_, fun z w => ?_, ?_⟩
  · apply op_selfadjoint
    rw [promote_star, hP.1]
  · rw [← op_mul, promote_mul, hP.2.1]
    split
    · rfl
    · rw [promote_zero, op_zero]
  · rw [← op_sum, ← promote_sum, hP.2.2, promote_one, op_one]

lemma op_commute {i j : Player} (h : i ≠ j)
    (X : Matrix (I i) (I i) ℂ) (Y : Matrix (I j) (I j) ℂ) :
    Commute (op (promote I i X)) (op (promote I j Y)) := by
  show op (promote I i X) * op (promote I j Y) = op (promote I j Y) * op (promote I i X)
  rw [← op_mul, ← op_mul, (promote_commute h X Y).eq]

def answers (z : Answers r) : Player → ZMod r := ![z.1.1, z.1.2, z.2.1, z.2.2]

omit [NeZero r] in
lemma answers_total (z : Answers r) : ∑ i, answers z i = answerTotal z := by
  rw [Fin.sum_univ_four]
  change z.1.1 + z.1.2 + z.2.1 + z.2.2 = _
  rw [add_assoc (z.1.1 + z.1.2)]
  rfl

/-- Toute stratégie tensorielle projective donne une stratégie commutante
de perte nulle, avec les mêmes probabilités sur les événements interdits. -/
theorem projective_to_commuting (q : (i : Player) → E → Q i) (t : E → ZMod r) (p : E → ℝ)
    (h : TensorPerfect q t) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : CompleteSpace V) (M : Commuting r Q V), M.gameLoss q t p = 0 := by
  obtain ⟨J, fin, dec, v, P, hv, hP, hwin⟩ := h
  let ψ : EuclideanSpace ℂ ((i : Player) → J i) := WithLp.toLp 2 v
  have hn : ‖ψ‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    exact hv
  let M : Commuting r Q (EuclideanSpace ℂ ((i : Player) → J i)) :=
    { v := ψ
      norm := hn
      P := fun i x z => op (promote J i (P i x z))
      pvm := fun i x => promote_pvm i (hP i x)
      cross := fun _ _ hij _ _ _ _ => op_commute hij _ _ }
  refine ⟨_, _, _, inferInstance, M, ?_⟩
  have hbad (e : E) (z : Answers r) (hz : answerTotal z ≠ t e) : M.clause q e z M.v = 0 := by
    let B := fun i : Player => P i (q i e) (answers z i)
    have he : M.clause q e z = op (tensor B) := by
      change ((op (promote J 0 (B 0)) * op (promote J 1 (B 1))) *
        (op (promote J 2 (B 2)) * op (promote J 3 (B 3)))) = _
      rw [← op_mul, ← op_mul, ← op_mul, promote_all]
    have h₀ : tensor B *ᵥ v = 0 := hwin e (answers z) (by rwa [answers_total])
    rw [he, op_apply]
    change WithLp.toLp 2 (tensor B *ᵥ v) = 0
    rw [h₀, WithLp.toLp_zero]
  unfold Commuting.gameLoss Commuting.loss losingMass
  apply Finset.sum_eq_zero
  intro e _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro z _
  split
  · rfl
  · rename_i hz
    rw [hbad e z hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem tensor_approx (q : (i : Player) → E → Q i) (t : E → ZMod r) (p : E → ℝ)
    (h : TensorPerfect q t) :
    ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (_ : NormedAddCommGroup V)
      (_ : InnerProductSpace ℂ V) (M : Commuting r Q V), M.gameLoss q t p < ε := by
  obtain ⟨V, n, ip, _, M, hM⟩ := projective_to_commuting q t p h
  exact fun ε hε => ⟨V, n, ip, M, hM.trans_lt hε⟩

end ProjectiveEmbedding

#print axioms phaseVector_eigen
#print axioms phaseVector_mass
#print axioms clock_unitary
#print axioms clock_period
#print axioms clock_spectral
#print axioms tensor_clock_eigen
#print axioms readout_unitary
#print axioms finite_strategy
#print axioms projective_strategy
#print axioms Commuting.ordered_gap
#print axioms free_necessary
#print axioms character_of_relations
#print axioms exact_protocol
#print axioms strategy_of_relations
#print axioms projective_to_commuting
#print axioms tensor_approx

end Xor4.Quantum
