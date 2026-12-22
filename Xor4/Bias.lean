import Xor4.Variable

/-! # Biais de la parité et coût de communication

Les réponses locales sont des fonctions arbitraires du mot entier reçu par
chaque joueur. Les tirages sont indépendants, de lois éventuellement distinctes.
-/

noncomputable section
namespace Xor4.Communication.Varying
open scoped BigOperators ComplexConjugate Classical
open Xor4.Quantum

variable {E I : Type} {A : I → Type} {Q : Player → Type} {r n b : ℕ} [NeZero r]

lemma sum_by_max {L : Type} [Fintype L] [Nonempty L] (f : L → ℝ) :
    ∃ j, (∑ i, f i) ≤ (Fintype.card L : ℝ) * f j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨j, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (f := f) (g := fun _ => f j) hj

lemma cover_mass [Fintype E] {L : Type} [Fintype L]
    (q : (i : I) → E → A i) {p : Fin n → E → ℝ} (hp : ∀ i, Law (p i))
    (t : E → ZMod r) (R : L → Tests A n) (z : L → ZMod r)
    (hR : ∀ x : Fin n → E, ∃ j, inside q (R j) x)
    (hz : ∀ j (x : Fin n → E), inside q (R j) x → (∑ i, t (x i)) = z j) :
    1 ≤ ∑ j, ‖corr q p t (R j)‖ := by
  have hh (j) : ‖corr q p t (R j)‖ =
      ∑ x, if inside q (R j) x then independent p x else 0 := by
    let W := fun x => if inside q (R j) x then independent p x else 0
    have hw : 0 ≤ ∑ x, W x :=
      Finset.sum_nonneg fun x _ => ite_nonneg ((joint_law hp).nn x) le_rfl
    have he : corr q p t (R j) = ((∑ x, W x : ℝ) : ℂ) * root (z j) := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Fintype.sum_congr _ _ fun x => ?_
      by_cases hx : inside q (R j) x
      · simp [hx, mark, hz _ _ hx, W]
      · simp [hx, W]
    rw [he, norm_mul, norm_root, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  simp only [hh]
  rw [Finset.sum_comm, ← (joint_law hp).total]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨j,hj⟩ := hR x
  have hnn (i : L) (_ : i ∈ Finset.univ) :
      0 ≤ if inside q (R i) x then independent p x else 0 :=
    ite_nonneg ((joint_law hp).nn x) le_rfl
  simpa only [ite_eq_left hj] using Finset.single_le_sum hnn (Finset.mem_univ j)

/-- Toute transcription correcte de b bits oblige r·2^b rectangles à
couvrir la promesse, même si la dernière réponse reste locale. -/
theorem talk_mass [Fintype E] (q : (i : I) → E → A i) {p : Fin n → E → ℝ}
    (hp : ∀ i, Law (p i)) (t : E → ZMod r) (T : Talk A r n b)
    (hT : ∀ x, T.run q x = ∑ i, t (x i)) :
    ∃ R : Tests A n, 1 ≤ (2:ℝ)^b * r * ‖corr q p t R‖ := by
  obtain ⟨R,hR,hr⟩ := T.rectangles q
  have hz (u : Transcript b r) (x : Fin n → E) (h : inside q (R u) x) :
      (∑ i, t (x i)) = u.2 := (hT x).symm.trans (hr _ _ h)
  obtain ⟨j,hj⟩ := sum_by_max fun i => ‖corr q p t (R i)‖
  refine ⟨R j, ?_⟩
  have hc : (Fintype.card (Transcript b r) : ℝ) = 2^b * (r:ℝ) := by
    simp [Transcript, ZMod.card]
  rw [← hc]
  exact (cover_mass q hp t R Prod.snd hR hz).trans hj

/-- Borne exponentielle pour le nombre de transcriptions nécessaires. -/
theorem transcript_bound [Fintype E] (q : (i : I) → E → A i) (t : E → ZMod r)
    {w : List (E × Bool)} {δ : ℝ} (hd : Decays q t w δ) :
    ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (n b : ℕ) (p : Fin n → E → ℝ), (∀ i, Law (p i)) →
      (∀ i, ∀ a ∈ w, δ ≤ p i a.1) → ∀ T : Talk A r n b,
      (∀ x, T.run q x = ∑ i, t (x i)) → 1 ≤ ((2:ℝ)^b * r)^k * ρ^n := by
  obtain ⟨k,ρ,hk,hρ,hlt,hu⟩ := hd
  refine ⟨k,max (1/2) ρ,hk,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hlt, ?_⟩
  intro n b p hp hpos T hT
  obtain ⟨R,hR⟩ := talk_mass q hp t T hT
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hR k
  rw [one_pow, mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((hu _ p hp hpos R).trans
    (pow_le_pow_left₀ hρ (le_max_right _ _) n)) (by positivity))

/-- Quatre fonctions de réponse, une par joueur. -/
abbrev Replies (Q : Player → Type) (n r : ℕ) := (i : Player) → (Fin n → Q i) → ZMod r

variable [Fintype E]

/-- Corrélation complexe des phases de la cible et de la somme des réponses. -/
def coefficient (q : (i : Player) → E → Q i) (p : Fin n → E → ℝ)
    (t : E → ZMod r) (f : Replies Q n r) : ℂ :=
  ∑ x, (independent p x : ℂ) * mark t x * conj (root (∑ i, f i (q i ∘ x)))

/-- Les quadruplets de réponses partitionnent la promesse en rectangles. -/
theorem coefficient_bound (q : (i : Player) → E → Q i) (p : Fin n → E → ℝ)
    (t : E → ZMod r) (f : Replies Q n r) :
    ∃ R : Tests Q n, ‖coefficient q p t f‖ ≤ (r:ℝ)^4 * ‖corr q p t R‖ := by
  let R := fun (y : Player → ZMod r) (i : Player) (x : Fin n → Q i) => f i x = y i
  have he : coefficient q p t f =
      ∑ y, corr q p t (R y) * conj (root (∑ i, y i)) := by
    unfold corr
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun x => ?_
    let u : Player → ZMod r := fun i => f i (q i ∘ x)
    have h (y) : inside q (R y) x ↔ u = y := ⟨fun h => funext h, fun h => congrFun h⟩
    simp only [h, ite_mul, zero_mul, Fintype.sum_ite_eq]
    rfl
  rw [he]
  obtain ⟨j,hj⟩ := sum_by_max fun i => ‖corr q p t (R i)‖
  refine ⟨R j, (norm_sum_le _ _).trans ?_⟩
  have hc : (Fintype.card (Player → ZMod r) : ℝ) = (r:ℝ)^4 := by
    simp [Player, ZMod.card]
  simp only [norm_mul, Complex.norm_conj, norm_root, mul_one, ← hc]
  exact hj

lemma root_one_two : root (1 : ZMod 2) = -1 := by
  have h : root (1 : ZMod 2)^2 = 1 := by
    rw [sq, ← root_add, show 1+1 = (0 : ZMod 2) by decide, root_zero]
  apply (sq_eq_one_iff.mp h).resolve_left
  intro hh
  have he : (1:ZMod 2) = 0 := ZMod.injective_stdAddChar (hh.trans root_zero.symm)
  exact one_ne_zero he

lemma root_two (z : ZMod 2) : root z = if z = 0 then 1 else -1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h z with rfl | rfl <;> simp [root_one_two]

/-- Probabilité de gagner la parité entière des n clauses. -/
def winParity (q : (i : Player) → E → Q i) (p : Fin n → E → ℝ)
    (t : E → ZMod 2) (f : Replies Q n 2) : ℝ :=
  ∑ x, if (∑ j, t (x j)) = ∑ i, f i (q i ∘ x) then independent p x else 0

theorem coefficient_real (q : (i : Player) → E → Q i) {p : Fin n → E → ℝ}
    (hp : ∀ i, Law (p i)) (t : E → ZMod 2) (f : Replies Q n 2) :
    coefficient q p t f = ((2 * winParity q p t f - 1 : ℝ) : ℂ) := by
  unfold winParity coefficient mark
  conv_rhs => rw [← (joint_law hp).total, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Complex.ofReal_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [mul_assoc, root_conj, ← root_add, ← sub_eq_add_neg, root_two]
  simp only [sub_eq_zero]
  split <;> push_cast <;> ring

def bias (q : (i : Player) → E → Q i) (p : Fin n → E → ℝ)
    (t : E → ZMod 2) (f : Replies Q n 2) : ℝ := |2 * winParity q p t f - 1|

theorem norm_coefficient (q : (i : Player) → E → Q i) {p : Fin n → E → ℝ}
    (hp : ∀ i, Law (p i)) (t : E → ZMod 2) (f : Replies Q n 2) :
    ‖coefficient q p t f‖ = bias q p t f := by
  rw [coefficient_real q hp t f, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- Les seize produits de signes associés à un rectangle, chacun
réalisable sans communication. -/
def choices (F : Tests Q n) (η : Player → Bool) : Replies Q n 2 :=
  fun i x => if η i = true ∧ ¬ F i x then 1 else 0

omit [Fintype E] in
lemma sign_sum (q : (i : Player) → E → Q i) (F : Tests Q n) (x : Fin n → E) :
    ∑ η, conj (root (∑ i, choices F η i (q i ∘ x))) =
      if inside q F x then 16 else 0 := by
  let z := fun i b => conj (root (if b = true ∧ ¬F i (q i ∘ x) then 1 else (0 : ZMod 2)))
  have he (η : Player → Bool) :
      conj (root (∑ i, choices F η i (q i ∘ x))) = ∏ i, z i (η i) := by
    rw [← root_sum, map_prod]
    rfl
  simp only [he]
  rw [← Fintype.prod_sum z]
  by_cases hx : inside q F x
  · have hs (i) : ∑ b, z i b = 2 := by
      simp [z, hx i, one_add_one_eq_two]
    rw [ite_eq_left hx]
    simp only [hs, Finset.prod_const, Finset.card_univ, Player, Fintype.card_fin]
    norm_num
  · have hh : ∃ i, ¬F i (q i ∘ x) := not_forall.mp hx
    obtain ⟨i,hi⟩ := hh
    rw [ite_eq_right hx]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [z, hi, root_one_two]

lemma sign_expansion (q : (i : Player) → E → Q i) (p : Fin n → E → ℝ)
    (t : E → ZMod 2) (F : Tests Q n) :
    ∑ η, coefficient q p t (choices F η) = 16 * corr q p t F := by
  unfold coefficient corr
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [← Finset.mul_sum, sign_sum]
  split <;> ring

theorem rectangle_bias (q : (i : Player) → E → Q i) {p : Fin n → E → ℝ}
    (hp : ∀ i, Law (p i)) (t : E → ZMod 2) (F : Tests Q n) :
    ∃ f : Replies Q n 2, ‖corr q p t F‖ ≤ bias q p t f := by
  obtain ⟨η,hη⟩ := sum_by_max fun j => ‖coefficient q p t (choices F j)‖
  refine ⟨choices F η, ?_⟩
  have he := (norm_sum_le _ (fun j => coefficient q p t (choices F j))).trans hη
  rw [sign_expansion, norm_mul, norm_coefficient q hp t] at he
  have hc : (Fintype.card (Player → Bool) : ℝ) = 16 := by
    simp [Player]
  have hs : ‖(16:ℂ)‖ = 16 := by norm_num
  rw [hs, hc] at he
  exact le_of_mul_le_mul_left he (by norm_num)

/-- Une communication bornée donne un biais minoré, pour toutes les
longueurs et toutes les lois, y compris celles de support réduit. -/
theorem positive_bias (q : (i : Player) → E → Q i) (t : E → ZMod 2)
    (hi : Interactive q t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (p : Fin n → E → ℝ), (∀ i, Law (p i)) →
      ∃ f : Replies Q n 2, ε ≤ bias q p t f := by
  obtain ⟨b,hb⟩ := hi
  refine ⟨1 / (2^b * 2), by positivity, ?_⟩
  intro n p hp
  obtain ⟨T,hT⟩ := hb n
  obtain ⟨F,hF⟩ := talk_mass q hp t T hT
  obtain ⟨f,hf⟩ := rectangle_bias q hp t F
  refine ⟨f, le_trans ?_ hf⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  simpa only [Nat.cast_ofNat] using hF

/-- Borne uniforme exponentielle pour toutes les fonctions de réponse.
Le facteur 16 est extérieur à la décroissance. -/
def BiasDecays (q : (i : Player) → E → Q i) (t : E → ZMod 2) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (p : Fin n → E → ℝ), (∀ i, Law (p i)) →
      (∀ i e, δ ≤ p i e) → ∀ f : Replies Q n 2, bias q p t f ^ k ≤ 16^k * ρ^n

theorem negative_bias (q : (i : Player) → E → Q i) (t : E → ZMod 2)
    {w : List (E × Bool)} (hw : ∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1)
    (hbad : total t w ≠ 0) {δ : ℝ} (hδ : 0 < δ) : BiasDecays q t δ := by
  obtain ⟨k,ρ,hk,hρ,hlt,hu⟩ := uniform_decay q t hw hbad hδ
  refine ⟨k,ρ,hk,hρ,hlt,?_⟩
  intro n p hp hpos f
  obtain ⟨F,hF⟩ := coefficient_bound q p t f
  rw [← norm_coefficient q hp t]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hF k)
  rw [mul_pow, show ((2 : ℕ) : ℝ)^4 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (hu n p hp (fun i a _ => hpos i a.1) F) (by positivity)

/-- Une relation contradictoire force un coût en bits linéaire en n, à
une constante additive près pour le joueur produisant la réponse. -/
theorem linear_cost [Fintype I] [Nonempty I] (q : (i : I) → E → A i)
    (t : E → ZMod r) {w : List (E × Bool)}
    (hw : ∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1)
    (hbad : total t w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (n b : ℕ) (p : Fin n → E → ℝ),
      (∀ i, Law (p i)) → (∀ i e, δ ≤ p i e) →
      ∀ T : Talk A r n b, (∀ x, T.run q x = ∑ i, t (x i)) →
      κ * n ≤ (b:ℝ) + Real.log r / Real.log 2 := by
  obtain ⟨k,ρ,hk,hρ,hlt,hu⟩ := transcript_bound q t (uniform_decay q t hw hbad hδ)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨-Real.log ρ / (k * Real.log 2),
    div_pos (neg_pos.mpr (Real.log_neg hρ hlt)) (mul_pos hk' h₂), ?_⟩
  intro n b p hp hpos T hT
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1)
    (hu n b p hp (fun i a _ => hpos i a.1) T hT)
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) hr.ne', Real.log_pow] at hh
  have hh' : -Real.log ρ * n ≤ (b * Real.log 2 + Real.log r) * k := by
    linarith
  apply (mul_le_mul_iff_left₀ (mul_pos hk' h₂)).mp
  calc
    _ = -Real.log ρ * n := by field_simp
    _ ≤ _ := hh'
    _ = _ := by field_simp

#print axioms transcript_bound
#print axioms linear_cost
#print axioms coefficient_real
#print axioms rectangle_bias
#print axioms positive_bias
#print axioms negative_bias

end Xor4.Communication.Varying
