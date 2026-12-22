import Xor4.Communication

/-! # Tirages indépendants de lois différentes

Les constantes sont choisies avant la longueur, les lois et les tests.
Une minoration commune suffit sur les lettres du seul mot témoin.
-/

noncomputable section
namespace Xor4.Communication.Varying
open scoped BigOperators ComplexConjugate Classical
open Xor4.Quantum

variable {E I Y : Type} {A : I → Type} {r n : ℕ} [NeZero r]

/-- Les coordonnées ont des lois arbitraires. -/
def independent (p : Fin n → E → ℝ) (x : Fin n → E) : ℝ := ∏ j, p j (x j)

lemma joint_law [Fintype E] {p : Fin n → E → ℝ} (hp : ∀ i, Law (p i)) :
    Law (independent p) where
  nn _ := Finset.prod_nonneg fun i _ => (hp i).nn _
  total := by
    have h := Fintype.prod_sum p
    have ht (i) := (hp i).total
    simpa only [ht, Finset.prod_const_one, independent] using h.symm

lemma joint_part [Fintype E] (p : Fin n → E → ℝ) (c : E → Y) (y : Fin n → Y) :
    part (fun x : Fin n → E => c ∘ x) (independent p) y =
      independent (fun i => part c (p i)) y := by
  unfold independent part
  rw [Fintype.prod_sum (fun (i : Fin n) (z : E) => if c z = y i then p i z else 0)]
  refine Fintype.sum_congr _ _ fun x => ?_
  have hh := (all_coordinates (c ∘ x) y (fun i => p i (x i))).symm
  by_cases h : c ∘ x = y
  · rw [ite_eq_left h] at hh ⊢
    exact hh
  · rw [ite_eq_right h] at hh ⊢
    exact hh

theorem joint_glue [Fintype E] (p : Fin n → E → ℝ) (c : E → Y) (x y : Fin n → E) :
    glue (independent p) (fun z : Fin n → E => c ∘ z) (x,y) =
      independent (fun i => glue (p i) c) (fun i => (x i, y i)) := by
  simp only [glue, joint_part]
  unfold independent
  simp only [glue]
  have hEq := all_coordinates (c ∘ y) (c ∘ x)
    (fun i => p i (x i) * p i (y i) / part c (p i) (c (x i)))
  simp only [Function.comp_apply] at hEq
  rw [hEq]
  by_cases h : c ∘ y = c ∘ x
  · simp only [ite_eq_left h, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Function.comp_apply]
  · simp only [ite_eq_right h]

lemma joint_mark [Fintype E] (p : Fin n → E → ℝ) (t : E → ZMod r) :
    ∑ x, (independent p x : ℂ) * mark t x = ∏ i, (∑ e, (p i e : ℂ) * root (t e)) := by
  simpa only [independent, Complex.ofReal_prod, mark_product, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun i e => (p i e : ℂ) * root (t e))).symm

def corr [Fintype E] (q : (i : I) → E → A i) (p : Fin n → E → ℝ) (t : E → ZMod r)
    (F : Tests A n) : ℂ :=
  ∑ x, if inside q F x then (independent p x : ℂ) * mark t x else 0

/-- Un pas de recollement pour tous les lecteurs choisis à la fois. -/
theorem corr_step [Fintype E] (q : (i : I) → E → A i) {p : Fin n → E → ℝ} (hp : ∀ i, Law (p i))
    (t : E → ZMod r) (F : Tests A n) (M : I → Prop) :
    ‖corr q p t F‖^2 ≤
      ‖corr (duplicate q M) (fun i => glue (p i) (key q M)) (diff t) (duplicateTests F M)‖ := by
  let c := key q M
  let K := fun x : Fin n → E => c ∘ x
  let ok := fun x : Fin n → E => ∀ i, M i → F i (q i ∘ x)
  let f := fun x : Fin n → E => if keep q F M x then mark t x else 0
  have hc (x y : Fin n → E) (h : K x = K y) : ok x ↔ ok y := by
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have he : q i ∘ x = q i ∘ y :=
      funext fun j => (key_eq q M (x j) (y j)).mp (congrFun h j) i hi
    rw [he]
  have h₁ : corr q p t F = ∑ x, if ok x then (independent p x : ℂ) * f x else 0 := by
    refine Fintype.sum_congr _ _ fun x => ?_
    have hh : inside q F x ↔ ok x ∧ keep q F M x := by
      exact ⟨fun h => ⟨fun i _ => h i, fun i _ => h i⟩, fun h i =>
        if hi : M i then h.1 i hi else h.2 i hi⟩
    by_cases h : ok x <;> by_cases k : keep q F M x <;> simp [hh, h, k, f]
  have h₂ : corr (duplicate q M) (fun i => glue (p i) c) (diff t) (duplicateTests F M) =
      ∑ a : (Fin n → E) × (Fin n → E), (glue (independent p) K a : ℂ) *
        (f a.1 * conj (f a.2)) := by
    let eqv := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => E)
    refine Fintype.sum_equiv eqv _ _ fun x => ?_
    change (if inside (duplicate q M) (duplicateTests F M) x
      then (independent (fun i => glue (p i) c) x : ℂ) * mark (diff t) x else 0) =
      (glue (independent p) (fun z : Fin n → E => c ∘ z) (Prod.fst ∘ x, Prod.snd ∘ x) : ℂ) *
        (f (Prod.fst ∘ x) * conj (f (Prod.snd ∘ x)))
    rw [joint_glue, duplicate_iff, mark_diff]
    have he : (fun i => ((Prod.fst ∘ x) i, (Prod.snd ∘ x) i)) = x := rfl
    rw [he]
    by_cases h : keep q F M (Prod.fst ∘ x) <;> by_cases k : keep q F M (Prod.snd ∘ x) <;>
      simp [f, h, k]
  rw [h₁, h₂]
  exact conditional_square (joint_law hp) K ok hc f

/-- Les masses requises au prochain tour sont uniformément minorées. -/
lemma glue_ge [Fintype E] {p : E → ℝ} (hp : Law p) (c : E → Y)
    {δ : ℝ} (hδ : 0 < δ) {x y : E} (hx : δ ≤ p x) (hy : δ ≤ p y) (h : c x = c y) :
    δ^2 ≤ glue p c (x,y) := by
  have hw : part c p (c x) ≤ 1 := by
    rw [← hp.total]
    unfold part
    apply Finset.sum_le_sum
    intro z _
    split
    · exact le_rfl
    · exact hp.nn _
  rw [glue, ite_eq_left h.symm, le_div_iff₀ (part_pos hp c (hδ.trans_le hx))]
  exact (mul_le_of_le_one_right (sq_nonneg _) hw).trans
    (by rw [sq]; exact mul_le_mul hx hy hδ.le (hp.nn _))

/-- Déficit de la moyenne contre une phase présente avec masse au moins δ. -/
lemma variance_atom [Fintype E] {p : E → ℝ} (hp : Law p) (t : E → ZMod r) (x : E)
    {δ : ℝ} (h : δ ≤ p x) :
    let μ := ∑ e, (p e : ℂ) * root (t e)
    δ * ‖root (t x) - μ‖ ^ 2 ≤ 1 - ‖μ‖ ^ 2 := by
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
  have hn (x : E) (_ : x ∈ Finset.univ) : 0 ≤ p x * ‖root (t x) - μ‖ ^ 2 :=
    mul_nonneg (hp.nn x) (sq_nonneg _)
  change δ * ‖root (t x) - μ‖ ^ 2 ≤ 1 - ‖μ‖ ^ 2
  rw [← hv]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    (Finset.single_le_sum hn (Finset.mem_univ _))

lemma mean_bound [Fintype E] {p : E → ℝ} (hp : Law p) (t : E → ZMod r) (x y : E)
    {δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ p x) (hy : δ ≤ p y) :
    ‖∑ e, (p e : ℂ) * root (t e)‖ ≤ 1 - δ * ‖root (t x) - root (t y)‖^2 / 8 := by
  let μ := ∑ e, (p e : ℂ) * root (t e)
  let a := ‖root (t x) - μ‖
  let b := ‖root (t y) - μ‖
  let c := ‖root (t x) - root (t y)‖
  have h₁ : δ * a^2 ≤ 1 - ‖μ‖^2 := variance_atom hp t x hx
  have h₂ : δ * b^2 ≤ 1 - ‖μ‖^2 := variance_atom hp t y hy
  have h₃ : c ≤ a + b := by
    unfold c a b
    rw [norm_sub_rev (root (t y)) μ]
    simpa only [sub_add_sub_cancel] using
      norm_add_le (root (t x) - μ) (μ - root (t y))
  have h₄ : c^2 ≤ 2*(a^2+b^2) := by
    have hc : 0 ≤ c := norm_nonneg _
    nlinarith [pow_le_pow_left₀ hc h₃ 2, sq_nonneg (a-b)]
  change ‖μ‖ ≤ 1 - δ*c^2/8
  linarith [sq_nonneg (1-‖μ‖), mul_le_mul_of_nonneg_left h₄ hδ.le]

/-- Une charge non nulle sur un mot équilibré exige deux lettres distinctes
du point de vue du caractère, indépendamment de la loi. -/
lemma witness_pair (t : E → ZMod r) (w : List (E × Bool))
    (hbal : ∀ b : ZMod r, total (fun _ => b) w = 0) (hbad : total t w ≠ 0) :
    ∃ a ∈ w, ∃ b ∈ w, root (t a.1) ≠ root (t b.1) := by
  have hw : w ≠ [] := by
    rintro rfl
    exact hbad rfl
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
  refine ⟨a, ha, ?_⟩
  by_contra! h
  have hc (z) (hz : z ∈ w) : t z.1 = t a.1 := ZMod.injective_stdAddChar (h z hz).symm
  apply hbad
  rw [← hbal (t a.1)]
  unfold total
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [charge, hc z hz]

/-- Les constantes sont uniformes sur toutes les longueurs et toutes les
lois indépendantes ayant la minoration δ sur les lettres du témoin w. -/
def Decays [Fintype E] (q : (i : I) → E → A i) (t : E → ZMod r)
    (w : List (E × Bool)) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (p : Fin n → E → ℝ), (∀ i, Law (p i)) →
      (∀ i, ∀ a ∈ w, δ ≤ p i a.1) → ∀ (F : Tests A n), ‖corr q p t F‖ ^ k ≤ ρ ^ n

theorem uniform_descent (D : Descent) (b : ℕ) :
    ∀ {E I : Type} {A : I → Type} [Fintype E] [Fintype I]
      (q : (i : I) → E → A i) (t : E → ZMod r) (w : List (E × Bool)) (δ : ℝ),
      0 < δ → (∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1) →
      (∀ z : ZMod r, total (fun _ => z) w = 0) → total t w ≠ 0 →
      (∀ i, D.rank (q i) w ≤ b) → Decays q t w δ := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro E I A fE fI q t w δ hδ hw hbal hbad hb
    by_cases hI : Nonempty I
    · obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun i => D.rank (q i) w) Finset.univ_nonempty
      let m := D.rank (q j) w
      let M := fun i => D.rank (q i) w = m
      have hm (i : I) : D.rank (q i) w ≤ m := hmax i (Finset.mem_univ _)
      obtain ⟨v,hv₁,hv₂,hs,hr⟩ := D.step q w m hw hm ⟨j,rfl⟩
      have hw' : ∀ i : Remaining M,
          evaluate (fun e => FreeGroup.of (duplicate q M i e)) v = 1 := by
        rintro ⟨⟨i,hi⟩,s⟩
        cases s
        · change evaluate (fun a : E × E => FreeGroup.of (q i a.2)) v = 1
          rw [← evaluate_project Prod.snd (fun e => FreeGroup.of (q i e))]
          exact evaluate_of_free id (fun e => FreeGroup.of (q i e)) _ hv₂
        · change evaluate (fun a : E × E => FreeGroup.of (q i a.1)) v = 1
          rw [← evaluate_project Prod.fst (fun e => FreeGroup.of (q i e)), hv₁]
          exact hw i
      have hbal' (a : ZMod r) : total (fun _ => a) v = 0 := by
        have ht := hbal a
        rw [← hv₁] at ht
        rw [total, projectWord, List.map_map] at ht
        exact ht
      have hbad' : total (diff t) v ≠ 0 := by
        rwa [total_diff, hv₁, total_trivial _ hv₂ t, sub_zero]
      have hbound : ∀ i : Remaining M, D.rank (duplicate q M i) v ≤ m - 1 := by
        rintro ⟨⟨i,hi⟩,s⟩
        have hh := hr i (lt_of_le_of_ne (hm i) hi)
        cases s
        · exact Nat.le_sub_one_of_lt hh.2
        · exact Nat.le_sub_one_of_lt hh.1
      have hmb : m - 1 < b := Nat.lt_of_lt_of_le (Nat.sub_lt (D.pos _ _) Nat.one_pos) (hb j)
      obtain ⟨k,ρ,hk,hρ,hlt,hu⟩ := ih (m - 1) hmb (duplicate q M) (diff t) v (δ^2)
        (pow_pos hδ _) hw' hbal' hbad' hbound
      refine ⟨2*k,ρ,Nat.mul_pos (by decide) hk,hρ,hlt,?_⟩
      intro n p hp hpos F
      have hpos' (i) (a) (ha : a ∈ v) : δ^2 ≤ glue (p i) (key q M) a.1 := by
        have hx : (a.1.1,a.2) ∈ w := by
          rw [← hv₁]
          exact List.mem_map.mpr ⟨a,ha,rfl⟩
        obtain ⟨z,hz,hzy⟩ := List.mem_map.mp (hs a ha).1
        have hy : δ ≤ p i a.1.2 := hzy ▸ hpos i z hz
        exact glue_ge (hp i) _ hδ (hpos i _ hx) hy ((key_eq q M _ _).mpr (hs a ha).2)
      rw [pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) (corr_step q hp t F M) k).trans
        (hu _ _ (fun i => (hp i).glue _) hpos' _)
    · obtain ⟨x,hx,y,hy,hxy⟩ := witness_pair t w hbal hbad
      let ρ := 1 - δ * ‖root (t x.1) - root (t y.1)‖^2 / 8
      have hρ : ρ < 1 := by
        unfold ρ
        exact sub_lt_self _ (div_pos (mul_pos hδ (pow_pos
          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _)) (by norm_num))
      refine ⟨1, max 0 ρ, Nat.one_pos, le_max_left _ _,
        max_lt zero_lt_one hρ, ?_⟩
      intro n p hp hpos F
      have he (x : Fin n → E) : inside q F x := fun i => (hI ⟨i⟩).elim
      simp only [corr, ite_eq_left (he _), joint_mark, pow_one, norm_prod]
      calc
        _ ≤ ∏ _i : Fin n, max 0 ρ := by
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun i _ => (mean_bound (hp i) t x.1 y.1 hδ (hpos i _ hx) (hpos i _ hy)).trans
              (le_max_right _ _)
        _ = _ := by simp

theorem uniform_decay [Fintype E] [Fintype I] [Nonempty I]
    (q : (i : I) → E → A i) (t : E → ZMod r) {w : List (E × Bool)}
    (hw : ∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1) (hbad : total t w ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) : Decays q t w δ := by
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => descent.rank (q i) w) Finset.univ_nonempty
  exact uniform_descent descent _ q t w δ hδ hw (balanced _ _ (hw j)) hbad
    (fun i => hmax i (Finset.mem_univ _))

#print axioms joint_glue
#print axioms corr_step
#print axioms mean_bound
#print axioms uniform_decay

end Xor4.Communication.Varying
