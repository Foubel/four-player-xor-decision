import Xor4.Collect

/-! # Réduction améliorée par dilatation graduée

Pour les colonnes d'un jeu, le module r·u·s suffit, où s et u sont des
multiplicateurs des deux saturations. Cela économise un bit par
coordonnée dans la synthèse binaire.
-/

noncomputable section
namespace Xor4.Quantum.ClassTwo
namespace Cell

variable {d : ℕ}

/-- Chaque lettre pointée ou non vérifie les deux conditions. -/
def Simple (x : Cell d ℤ) : Prop :=
  x.c = 0 ∧ ∀ k : Pair d, x.a k.val.1 * x.a k.val.2 = 0

lemma simple_one : Simple (1 : Cell d ℤ) :=
  ⟨rfl, fun k => by simp⟩

lemma simple_letter (i : Fin d) : Simple (Xor4.letter i) := by
  refine ⟨rfl, fun k => ?_⟩
  have h : k.val.1 ≠ k.val.2 := ne_of_lt k.property
  by_cases h₁ : k.val.1 = i
  · have h₂ : k.val.2 ≠ i := fun hi => h (h₁.trans hi.symm)
    simp [Xor4.letter, h₂]
  · simp [Xor4.letter, h₁]

def dilate (d t : ℕ) : Cell d ℤ →* Cell d ℤ where
  toFun x := ⟨fun j => (t : ℤ)*x.a j, fun k => (t : ℤ)^2*x.c k⟩
  map_one' := by
    apply Cell.ext <;> funext j <;> simp
  map_mul' x y := by
    apply Cell.ext <;> funext j <;> simp only [a_mul, c_mul] <;> ring

lemma dilate_simple (t : ℕ) {x : Cell d ℤ} (h : Simple x) :
    dilate d t x = x ^ t := by
  apply Cell.ext
  · funext j
    exact (a_pow x t j).symm
  · funext k
    change (t : ℤ)^2*x.c k = _
    apply (Int.mul_eq_mul_left_iff (by decide : (2 : ℤ) ≠ 0)).mp
    rw [twice_c_pow, mul_assoc ((t : ℤ)-1), h.2 k, h.1]
    simp

end Cell

variable {E : Type*} {d : Fin 4 → ℕ} {r s u : ℕ}

/-- Homomorphisme gradué de l'espace des colonnes. -/
def dilation (d : Fin 4 → ℕ) (t : ℕ) : Columns d ℤ →* Columns d ℤ where
  toFun x := fun i => Cell.dilate (d i) t (x i)
  map_one' := by funext i; exact map_one _
  map_mul' x y := by funext i; exact map_mul _ _ _

@[simp] lemma first_dilation (t : ℕ) (x : Columns d ℤ) :
    first (dilation d t x) = t • first x := by
  funext i j
  simp only [Pi.smul_apply, nsmul_eq_mul]
  rfl

lemma second_dilation (t : ℕ) (x : Columns d ℤ) :
    second (dilation d t x) = t • (t • second x) := by
  funext i k
  simp only [Pi.smul_apply, nsmul_eq_mul]
  change (t : ℤ)^2*(x i).c k = (t : ℤ)*((t : ℤ)*(x i).c k)
  ring

variable (g : E → Columns d ℤ)
variable (hg : ∀ e i, Cell.Simple (g e i))

include hg in
lemma dilation_generator (e : E) (t : ℕ) : dilation d t (g e) = g e ^ t := by
  funext i
  exact Cell.dilate_simple t (hg e i)

include hg in
theorem dilation_lift (t : ℕ) (χ : (FreeGroup.lift g).range →* Circle)
    (y : (FreeGroup.lift g).range) :
    ∃ z : (FreeGroup.lift g).range, z.val = dilation d t y.val ∧ χ z = χ y ^ t := by
  let ρ := FreeGroup.lift g
  let f := FreeGroup.lift (fun e : E => FreeGroup.of e ^ t)
  have he : (dilation d t).comp ρ = ρ.comp f := by
    apply FreeGroup.ext_hom
    intro e
    simpa [ρ, f] using dilation_generator g hg e t
  have hs : (χ.comp ρ.rangeRestrict).comp f =
      (χ.comp ρ.rangeRestrict) ^ t := by
    apply FreeGroup.ext_hom
    intro e
    simp [f]
  obtain ⟨w, hw⟩ := ρ.rangeRestrict_surjective y
  refine ⟨ρ.rangeRestrict (f w), ?_, ?_⟩
  · rw [← hw]
    exact (DFunLike.congr_fun he w).symm
  · rw [← hw]
    simpa only [MonoidHom.comp_apply, MonoidHom.pow_apply] using DFunLike.congr_fun hs w

include hg in
theorem kernel_dilated (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (centralImage (FreeGroup.lift g).range) u)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ r = 1)
    (x : (FreeGroup.lift g).range) (hx : reduce d (r*u*s) x.val = 1) :
    χ x = 1 := by
  let t := r*u
  have ht : 0 < t := Nat.mul_pos hr hu
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (reduction_kernel_iff _ _).mp hx
  obtain ⟨y, hy⟩ := hA _ (Nat.mul_pos ht hs).ne' a ⟨x, ha⟩
  obtain ⟨z, hz, hz'⟩ := dilation_lift g hg t χ y
  have he : first x.val = first z.val := by
    rw [ha, hz, first_dilation, hy, ← mul_smul]
  let w := x * z⁻¹
  have hw : first w.val = 0 := by
    rw [show w = x * z⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      first_mul_inv, he, sub_self]
  have hw' : second w.val = t • (s • c - t • second y.val) := by
    rw [show w = x * z⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      second_mul_inv he, hz, second_dilation, hc, smul_sub, ← mul_smul t s]
  obtain ⟨k, hk, hk'⟩ := hC _ ht.ne' _ ⟨w, hw, hw'⟩
  have hkw : k ^ r = w := by
    apply Subtype.ext
    apply columns_ext
    · rw [Subgroup.coe_pow, first_pow, hk, smul_zero, hw]
    · rw [Subgroup.coe_pow, second_central_pow hk, hk', ← mul_smul, hw']
  have hx' : x = k ^ r * z := by
    rw [hkw]
    exact (inv_mul_cancel_right x z).symm
  rw [hx', map_mul, map_pow, hχ, hz', show t = r*u from rfl, pow_mul, hχ, one_pow, one_mul]

include hg in
theorem reduced_character (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (centralImage (FreeGroup.lift g).range) u)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ r = 1) :
    ∃ η : (FreeGroup.lift g).range.map (reduce d (r*u*s)) →* Circle,
      ∀ x, η ((reduce d (r*u*s)).subgroupMap (FreeGroup.lift g).range x) = χ x :=
  descend _ χ (kernel_dilated g hg hr hs hu hA hC χ hχ)

include hg in
theorem reduced_binary_character {c : ℕ} (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (centralImage (FreeGroup.lift g).range) u)
    (hc : s * u ≤ 2 ^ c)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃ η : (FreeGroup.lift g).range.map (reduce d (2^(1+c))) →* Circle,
      ∀ x, η ((reduce d (2^(1+c))).subgroupMap (FreeGroup.lift g).range x) = χ x := by
  have h₂ : 0 < (2 : ℕ) := by decide
  apply binary_character (Nat.mul_pos (Nat.mul_pos h₂ hu) hs) _ χ hχ
    (kernel_dilated g hg h₂ hs hu hA hC χ hχ)
  rw [pow_add, pow_one, show 2 * u * s = 2 * (s*u) by ring]
  exact Nat.mul_le_mul_left _ hc

#print axioms Cell.simple_letter
#print axioms dilation_lift
#print axioms reduced_character
#print axioms reduced_binary_character

end Xor4.Quantum.ClassTwo
