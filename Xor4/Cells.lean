import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate

open scoped BigOperators
noncomputable section
namespace Xor4.Quantum

/-! ## Passage effectif à un quotient fini

La loi des coordonnées de classe deux est construite ici avec une dimension
indépendante par lecteur. Les deux hypothèses de saturation concernent
uniquement des réseaux abéliens. Elles seront également prouvées sous une
hypothèse de mineur dans la partie linéaire.
-/

namespace ClassTwo

abbrev Pair (d : ℕ) := {x : Fin d × Fin d // x.1 < x.2}

@[ext] structure Cell (d : ℕ) (R : Type) where
  a : Fin d → R
  c : Pair d → R
  deriving DecidableEq

namespace Cell

variable {d : ℕ} {R : Type}

def coords : Cell d R ≃ (Fin d → R) × (Pair d → R) where
  toFun x := (x.a, x.c)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype R] : Fintype (Cell d R) := Fintype.ofEquiv _ coords.symm

/-- Dimension exacte du registre local de groupe. -/
theorem card (d m : ℕ) [NeZero m] :
    Fintype.card (Cell d (ZMod m)) = m ^ (d + d.choose 2) := by
  have hp : Fintype.card (Pair d) = d.choose 2 := by
    change Fintype.card {x : Fin d × Fin d // x.1 < x.2} = _
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  rw [Fintype.card_congr coords, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, hp, ZMod.card, pow_add]

variable [CommRing R]

instance : One (Cell d R) := ⟨⟨0,0⟩⟩
instance : Mul (Cell d R) := ⟨fun x y =>
  ⟨fun i => x.a i + y.a i,
    fun k => x.c k + y.c k + x.a k.val.1 * y.a k.val.2⟩⟩
instance : Inv (Cell d R) := ⟨fun x =>
  ⟨fun i => -x.a i, fun k => -x.c k + x.a k.val.1 * x.a k.val.2⟩⟩

@[simp] lemma a_one (i : Fin d) : (1 : Cell d R).a i = 0 := rfl
@[simp] lemma c_one (k : Pair d) : (1 : Cell d R).c k = 0 := rfl
@[simp] lemma a_mul (x y : Cell d R) (i : Fin d) : (x*y).a i = x.a i + y.a i := rfl
@[simp] lemma c_mul (x y : Cell d R) (k : Pair d) :
    (x*y).c k = x.c k + y.c k + x.a k.val.1 * y.a k.val.2 := rfl
@[simp] lemma a_inv (x : Cell d R) (i : Fin d) : (x⁻¹).a i = -x.a i := rfl
@[simp] lemma c_inv (x : Cell d R) (k : Pair d) :
    (x⁻¹).c k = -x.c k + x.a k.val.1 * x.a k.val.2 := rfl

instance : Group (Cell d R) where
  mul_assoc x y z := by
    apply Cell.ext <;> funext i <;> simp only [a_mul, c_mul] <;> ring
  one_mul x := by
    apply Cell.ext <;> funext i <;> simp
  mul_one x := by
    apply Cell.ext <;> funext i <;> simp
  inv_mul_cancel x := by
    apply Cell.ext <;> funext i <;> simp

lemma a_pow (x : Cell d R) (n : ℕ) (i : Fin d) :
    (x ^ n).a i = (n : R) * x.a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, a_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- Écriture sans division par deux, valable aussi en caractéristique paire. -/
lemma twice_c_pow (x : Cell d R) (n : ℕ) (k : Pair d) :
    2 * (x ^ n).c k = (n : R) *
      (2 * x.c k + ((n : R) - 1) * x.a k.val.1 * x.a k.val.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, c_mul, a_pow, mul_add, mul_add, ih, Nat.cast_succ]
    ring

lemma c_pow_even (x : Cell d ℤ) (t : ℕ) (k : Pair d) :
    (x ^ (2*t)).c k = (t : ℤ) *
      (2 * x.c k + (2*(t : ℤ) - 1) * x.a k.val.1 * x.a k.val.2) := by
  apply (Int.mul_eq_mul_left_iff (by decide : (2 : ℤ) ≠ 0)).mp
  rw [twice_c_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring

lemma c_pow_odd (x : Cell d ℤ) (t : ℕ) (k : Pair d) :
    (x ^ (2*t+1)).c k = ((2*t+1 : ℕ) : ℤ) *
      (x.c k + (t : ℤ) * x.a k.val.1 * x.a k.val.2) := by
  apply (Int.mul_eq_mul_left_iff (by decide : (2 : ℤ) ≠ 0)).mp
  rw [twice_c_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

def reduce (d m : ℕ) : Cell d ℤ →* Cell d (ZMod m) where
  toFun x := ⟨fun i => (x.a i : ZMod m), fun k => (x.c k : ZMod m)⟩
  map_one' := by
    apply Cell.ext <;> funext i <;> simp
  map_mul' x y := by
    apply Cell.ext <;> funext i <;> simp

@[simp] lemma reduce_a (m : ℕ) (x : Cell d ℤ) (i : Fin d) :
    (reduce d m x).a i = (x.a i : ZMod m) := rfl

@[simp] lemma reduce_c (m : ℕ) (x : Cell d ℤ) (k : Pair d) :
    (reduce d m x).c k = (x.c k : ZMod m) := rfl

end Cell

abbrev Columns (d : (Fin 4) → ℕ) (R : Type) := (i : (Fin 4)) → Cell (d i) R
abbrev A (d : (Fin 4) → ℕ) := (i : (Fin 4)) → Fin (d i) → ℤ
abbrev C (d : (Fin 4) → ℕ) := (i : (Fin 4)) → Pair (d i) → ℤ

variable {d : (Fin 4) → ℕ}

def first (x : Columns d ℤ) : A d := fun i => (x i).a
def second (x : Columns d ℤ) : C d := fun i => (x i).c

lemma columns_ext {x y : Columns d ℤ} (ha : first x = first y) (hc : second x = second y) :
    x = y := funext fun i => Cell.ext (congrFun ha i) (congrFun hc i)

lemma first_pow (x : Columns d ℤ) (n : ℕ) : first (x ^ n) = n • first x := by
  funext i j
  simp only [first, Pi.pow_apply, Cell.a_pow, Pi.smul_apply, nsmul_eq_mul]

lemma first_mul_inv (x y : Columns d ℤ) : first (x * y⁻¹) = first x - first y := by
  funext i j
  simp only [first, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, Cell.a_mul, Cell.a_inv, sub_eq_add_neg]

lemma second_mul_inv {x y : Columns d ℤ} (h : first x = first y) :
    second (x * y⁻¹) = second x - second y := by
  funext i k
  have h' : (x i).a = (y i).a := congrFun h i
  simp only [second, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, Cell.c_mul, Cell.c_inv, Cell.a_inv, h']
  ring

lemma second_central_pow {x : Columns d ℤ} (h : first x = 0) (n : ℕ) :
    second (x ^ n) = n • second x := by
  funext i k
  have h' : (x i).a = 0 := congrFun h i
  apply (Int.mul_eq_mul_left_iff (by decide : (2 : ℤ) ≠ 0)).mp
  simp only [second, Pi.pow_apply, Cell.twice_c_pow, Pi.smul_apply, nsmul_eq_mul, h', Pi.zero_apply]
  ring

lemma second_double_pow (x : Columns d ℤ) (t : ℕ) :
    ∃ c : C d, second (x ^ (2*t)) = t • c := by
  refine ⟨fun i k => 2 * (x i).c k + (2*(t : ℤ)-1) * (x i).a k.val.1 * (x i).a k.val.2, ?_⟩
  funext i k
  simp only [second, Pi.pow_apply, Cell.c_pow_even, Pi.smul_apply, nsmul_eq_mul]

def reduce (d : (Fin 4) → ℕ) (m : ℕ) : Columns d ℤ →* Columns d (ZMod m) where
  toFun x i := Cell.reduce (d i) m (x i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma reduction_kernel_iff (m : ℕ) (x : Columns d ℤ) :
    reduce d m x = 1 ↔ (∃ a : A d, first x = m • a) ∧ (∃ c : C d, second x = m • c) := by
  constructor
  · intro h
    have ha (i : (Fin 4)) (j : Fin (d i)) : (m : ℤ) ∣ (x i).a j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrArg (fun y : Columns d (ZMod m) => (y i).a j) h
    have hc (i : (Fin 4)) (k : Pair (d i)) : (m : ℤ) ∣ (x i).c k := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrArg (fun y : Columns d (ZMod m) => (y i).c k) h
    constructor
    · refine ⟨fun i j => Classical.choose (ha i j), ?_⟩
      funext i j
      simp only [first, Pi.smul_apply, nsmul_eq_mul]
      exact Classical.choose_spec (ha i j)
    · refine ⟨fun i k => Classical.choose (hc i k), ?_⟩
      funext i k
      simp only [second, Pi.smul_apply, nsmul_eq_mul]
      exact Classical.choose_spec (hc i k)
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    funext i
    apply Cell.ext
    · funext j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((x i).a j) m).mpr
      exact ⟨a i j, by simpa only [first, Pi.smul_apply, nsmul_eq_mul] using congrFun (congrFun ha i) j⟩
    · funext k
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((x i).c k) m).mpr
      exact ⟨c i k, by simpa only [second, Pi.smul_apply, nsmul_eq_mul] using congrFun (congrFun hc i) k⟩

/-- L'image des premières coordonnées. -/
def firstImage (H : Subgroup (Columns d ℤ)) : AddSubgroup (A d) where
  carrier := {a | ∃ h : H, first h.val = a}
  zero_mem' := ⟨1, rfl⟩
  add_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x*y, rfl⟩
  neg_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨x⁻¹, rfl⟩

/-- Les coordonnées centrales des éléments de première coordonnée nulle. -/
def centralImage (H : Subgroup (Columns d ℤ)) : AddSubgroup (C d) where
  carrier := {c | ∃ h : H, first h.val = 0 ∧ second h.val = c}
  zero_mem' := ⟨1, rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x*y, ?_, ?_⟩
    · change first x.val + first y.val = 0
      rw [hx, hy, add_zero]
    · funext i k
      have h : (x.val i).a = 0 := congrFun hx i
      simp only [second, Subgroup.coe_mul, Pi.mul_apply, Pi.add_apply, Cell.c_mul, h,
        Pi.zero_apply, zero_mul, add_zero]
  neg_mem' := by
    rintro a ⟨x, hx, rfl⟩
    refine ⟨x⁻¹, ?_, ?_⟩
    · change -first x.val = 0
      rw [hx, neg_zero]
    · funext i k
      have h : (x.val i).a = 0 := congrFun hx i
      simp only [second, Subgroup.coe_inv, Pi.inv_apply, Pi.neg_apply, Cell.c_inv, h,
        Pi.zero_apply, zero_mul, add_zero]

/-- Le multiplicateur s envoie la saturation du réseau L dans L. -/
def Clears {T : Type*} [AddCommGroup T] (L : AddSubgroup T) (s : ℕ) : Prop :=
  ∀ (n : ℕ), n ≠ 0 → ∀ v : T, n • v ∈ L → s • v ∈ L

def modulus (r s u : ℕ) : ℕ := 2 * (r*u) * s

lemma modulus_pos {r s u : ℕ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    0 < modulus r s u := by unfold modulus ; positivity

variable {H : Subgroup (Columns d ℤ)} {r s u : ℕ}

/-- Factorisation du noyau en une puissance r-ième centrale et une puissance
d'exposant 2ru. Les deux facteurs sont dans H. Le facteur deux ne suppose
aucune inversibilité de 2 dans l'anneau réduit. -/
theorem kernel_factorization (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage H) s) (hC : Clears (centralImage H) u)
    (x : H) (hx : reduce d (modulus r s u) x.val = 1) :
    ∃ k y : H, first k.val = 0 ∧ x = k ^ r * y ^ (2 * (r*u)) := by
  let t := r*u
  have ht : 0 < t := Nat.mul_pos hr hu
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (reduction_kernel_iff _ _).mp hx
  obtain ⟨y, hy⟩ := hA _ (modulus_pos hr hs hu).ne' a ⟨x, ha⟩
  let z := y ^ (2*t)
  have he : first x.val = first z.val := by
    rw [ha, show z = y ^ (2*t) from rfl, Subgroup.coe_pow, first_pow, hy,
      ← mul_smul]
    rfl
  let w := x * z⁻¹
  have hw : first w.val = 0 := by
    rw [show w = x * z⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      first_mul_inv, he, sub_self]
  obtain ⟨b, hb⟩ := second_double_pow y.val t
  have hw' : second w.val = t • ((2*s) • c - b) := by
    rw [show w = x * z⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      second_mul_inv he, show z = y ^ (2*t) from rfl, Subgroup.coe_pow, hb, hc,
      smul_sub, ← mul_smul, show modulus r s u = t * (2*s) from by unfold modulus t ; ring]
  obtain ⟨k, hk, hk'⟩ := hC _ ht.ne' ((2*s) • c - b) ⟨w, hw, hw'⟩
  have hkw : k ^ r = w := by
    apply Subtype.ext
    apply columns_ext
    · rw [Subgroup.coe_pow, first_pow, hk, smul_zero, hw]
    · rw [Subgroup.coe_pow, second_central_pow hk, hk', ← mul_smul, hw']
  refine ⟨k, y, hk, ?_⟩
  rw [hkw]
  exact (inv_mul_cancel_right x z).symm

/-- Le caractère est trivial sur le noyau de la réduction. -/
theorem kernel_character (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage H) s) (hC : Clears (centralImage H) u)
    (χ : H →* Circle) (hχ : ∀ x, χ x ^ r = 1) (x : H)
    (hx : reduce d (modulus r s u) x.val = 1) : χ x = 1 := by
  obtain ⟨k, y, _, hx'⟩ := kernel_factorization hr hs hu hA hC x hx
  rw [hx', map_mul, map_pow, hχ, map_pow, show 2 * (r*u) = r * (2*u) from by ring,
    pow_mul, hχ, one_pow, one_mul]

theorem descend (m : ℕ) (χ : H →* Circle)
    (hker : ∀ x : H, reduce d m x.val = 1 → χ x = 1) :
    ∃ χ' : H.map (reduce d m) →* Circle,
      ∀ x : H, χ' ((reduce d m).subgroupMap H x) = χ x := by
  let f := (reduce d m).subgroupMap H
  have hf : Function.Surjective f := MonoidHom.subgroupMap_surjective _ _
  have hk : f.ker ≤ χ.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply hker
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  exact ⟨f.liftOfSurjective hf ⟨χ,hk⟩, fun x =>
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) ⟨χ,hk⟩ x⟩

/-- Le caractère descend au sous-groupe image, sans extension demandée au
groupe ambiant. -/
theorem finite_character (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage H) s) (hC : Clears (centralImage H) u)
    (χ : H →* Circle) (hχ : ∀ x, χ x ^ r = 1) :
    ∃ χ' : H.map (reduce d (modulus r s u)) →* Circle,
      ∀ x : H, χ' ((reduce d (modulus r s u)).subgroupMap H x) = χ x :=
  descend _ χ (kernel_character hr hs hu hA hC χ hχ)

section Lattice

variable {T : Type*} [AddCommGroup T]

def saturation (L : AddSubgroup T) : AddSubgroup T where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ L}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm n m x]
    exact L.add_mem (L.nsmul_mem hx _) (L.nsmul_mem hy _)
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg] ; exact L.neg_mem hx⟩

/-- Existence de multiplicateurs pour tout sous-groupe d'un réseau entier
de rang fini, indépendamment du choix algorithmique des mineurs. -/
theorem exists_clears [IsNoetherian ℤ T] (L : AddSubgroup T) :
    ∃ s : ℕ, 0 < s ∧ Clears L s := by
  let M := AddSubgroup.toIntSubmodule (saturation L)
  obtain ⟨k, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian M)
  have he (i : Fin k) : ∃ n : ℕ, 0 < n ∧ n • v i ∈ L := by
    change v i ∈ M
    rw [← hv]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose f hf hmem using he
  let s := ∏ i, f i
  have hc (i : Fin k) : s • v i ∈ L := by
    have hdiv : f i ∣ s := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := hdiv
    rw [ha, mul_smul, smul_comm]
    exact L.nsmul_mem (hmem i) a
  refine ⟨s, Finset.prod_pos fun i _ => hf i, ?_⟩
  intro n hn x hx
  have hx' : x ∈ M := ⟨n, Nat.pos_of_ne_zero hn, hx⟩
  rw [← hv] at hx'
  refine Submodule.span_induction (p := fun y _ => s • y ∈ L) ?_ ?_ ?_ ?_ hx'
  · rintro a ⟨i, rfl⟩
    exact hc i
  · simp
  · intro y z _ _ hy hz
    rw [smul_add]
    exact L.add_mem hy hz
  · intro a y _ hy
    rw [smul_comm]
    exact L.zsmul_mem hy a

/-- Règle de Cramer. f lit les lignes retenues et les v_j sont les colonnes
retenues. L'injectivité de la restriction de f à L est la condition de rang
à vérifier. Le déterminant peut valoir ±1, y compris au rang zéro. -/
theorem clears_minor [IsAddTorsionFree T] {J : Type*} [Fintype J] [DecidableEq J]
    (L : AddSubgroup T) (f : T →+ (J → ℤ)) (v : J → T) (hv : ∀ j, v j ∈ L)
    (hf : ∀ x ∈ L, f x = 0 → x = 0) :
    Clears L (Matrix.of fun i j => f (v j) i).det.natAbs := by
  let N := Matrix.of fun i j => f (v j) i
  intro n hn x hx
  let y := N.adjugate.mulVec (f x)
  let w := ∑ j : J, y j • v j
  have hw : w ∈ L := L.sum_mem fun j _ => L.zsmul_mem (hv j) (y j)
  have he : f w = N.det • f x := by
    calc
      _ = N.mulVec y := by
        unfold w
        rw [map_sum]
        funext i
        rw [Finset.sum_apply]
        exact Fintype.sum_congr _ _ fun j => by
          simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_comm (y j)]
          rfl
      _ = _ := by
        rw [show y = N.adjugate.mulVec (f x) from rfl, Matrix.mulVec_mulVec,
          Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hw' : w = N.det • x := by
    apply sub_eq_zero.mp
    apply (nsmul_eq_zero_iff_right hn).mp
    apply hf
    · rw [smul_sub, smul_comm n N.det x]
      exact L.sub_mem (L.nsmul_mem hw _) (L.zsmul_mem hx _)
    · rw [map_nsmul, map_sub, map_zsmul, he, sub_self, smul_zero]
  rw [hw'] at hw
  change N.det.natAbs • x ∈ L
  rcases Int.natAbs_eq_iff.mp (rfl : N.det.natAbs = N.det.natAbs) with h | h
  · rw [h, natCast_zsmul] at hw
    exact hw
  · rw [h, neg_smul, natCast_zsmul] at hw
    exact L.neg_mem_iff.mp hw

end Lattice

/-- Le choix des multiplicateurs ne demande pas que le sous-groupe soit
fourni avec une base finie. -/
theorem exists_finite_character (hr : 0 < r)
    (χ : H →* Circle) (hχ : ∀ x, χ x ^ r = 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ χ' : H.map (reduce d m) →* Circle,
      ∀ x : H, χ' ((reduce d m).subgroupMap H x) = χ x := by
  obtain ⟨s,hs,hA⟩ := exists_clears (firstImage H)
  obtain ⟨u,hu,hC⟩ := exists_clears (centralImage H)
  exact ⟨modulus r s u, modulus_pos hr hs hu, finite_character hr hs hu hA hC χ hχ⟩

/-! ### Version binaire

Une preuve directe évite le théorème chinois. Si x est trivial modulo b,
sa puissance d'exposant impair h est triviale modulo bh. La raison est la
divisibilité de h(h−1)/2 par h. Cette identité est fausse pour h pair.
-/

lemma reduction_of_dvd {m n : ℕ} (h : m ∣ n) {x : Columns d ℤ} (hx : reduce d n x = 1) :
    reduce d m x = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (reduction_kernel_iff _ _).mp hx
  exact (reduction_kernel_iff _ _).mpr
    ⟨⟨k • a, ha.trans (mul_smul _ _ _)⟩, ⟨k • c, hc.trans (mul_smul _ _ _)⟩⟩

lemma reduction_odd_power {b : ℕ} {x : Columns d ℤ} (hx : reduce d b x = 1) (k : ℕ) :
    reduce d (b * (2*k+1)) (x ^ (2*k+1)) = 1 := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (reduction_kernel_iff _ _).mp hx
  apply (reduction_kernel_iff _ _).mpr
  constructor
  · refine ⟨a, ?_⟩
    rw [first_pow, ha, ← mul_smul, mul_comm (2*k+1)]
  · refine ⟨fun i j => c i j + (k : ℤ) * a i j.val.1 * (x i).a j.val.2, ?_⟩
    funext i j
    have ha' : (x i).a j.val.1 = (b : ℤ) * a i j.val.1 := by
      simpa only [first, Pi.smul_apply, nsmul_eq_mul] using congrFun (congrFun ha i) j.val.1
    have hc' : (x i).c j = (b : ℤ) * c i j := by
      simpa only [second, Pi.smul_apply, nsmul_eq_mul] using congrFun (congrFun hc i) j
    simp only [second, Pi.pow_apply, Cell.c_pow_odd, Pi.smul_apply, nsmul_eq_mul, ha', hc',
      Nat.cast_mul]
    ring

/-- Tout module puissance de deux au moins aussi grand que le module de
départ convient pour le caractère de signes. -/
theorem binary_character {m ℓ : ℕ} (hm : 0 < m) (hmℓ : m ≤ 2 ^ ℓ)
    (χ : H →* Circle) (hχ : ∀ x, χ x ^ 2 = 1)
    (hker : ∀ x : H, reduce d m x.val = 1 → χ x = 1) :
    ∃ χ' : H.map (reduce d (2^ℓ)) →* Circle,
      ∀ x : H, χ' ((reduce d (2^ℓ)).subgroupMap H x) = χ x := by
  obtain ⟨b, h, hh, he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hb : b ≤ ℓ := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_of_dvd hm ⟨h, he⟩).trans hmℓ
  obtain ⟨k, hk⟩ := hh
  rw [hk] at he
  apply descend
  intro x hx
  have hx' := reduction_of_dvd (Nat.pow_dvd_pow 2 hb) hx
  have hy : χ (x ^ (2*k+1)) = 1 := by
    apply hker
    rw [Subgroup.coe_pow, he]
    exact reduction_odd_power hx' k
  rw [map_pow, pow_succ, pow_mul, hχ, one_pow, one_mul] at hy
  exact hy

theorem binary_fixed_character {c : ℕ} (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage H) s) (hC : Clears (centralImage H) u)
    (hc : s * u ≤ 2 ^ c) (χ : H →* Circle) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃ χ' : H.map (reduce d (2^(2+c))) →* Circle,
      ∀ x : H, χ' ((reduce d (2^(2+c))).subgroupMap H x) = χ x := by
  have h₂ : 0 < (2 : ℕ) := by decide
  apply binary_character (modulus_pos h₂ hs hu) _ χ hχ (kernel_character h₂ hs hu hA hC χ hχ)
  rw [modulus, pow_add, show 2 * (2 * u) * s = 2^2 * (s*u) by ring]
  exact Nat.mul_le_mul_left _ hc


#print axioms Cell.card
#print axioms kernel_factorization
#print axioms clears_minor
#print axioms exists_finite_character
#print axioms binary_fixed_character

end ClassTwo
end Xor4.Quantum
