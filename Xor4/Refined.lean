import Xor4.Qubits

/-! # Quotient adapté au réseau des commutateurs

On peut corriger une dilatation par un élément du dérivé, tué par tout
caractère. Les deux divisibilités requises sont u ∣ ts et u ∣ t². En
particulier t = ppcm(r,u) fonctionne. Pour les signes, on peut prendre
le module us si u est pair et le module 2s si u est impair.
-/

noncomputable section
namespace Xor4.Quantum.ClassTwo
open scoped commutatorElement

variable {E : Type*} {d : Fin 4 → ℕ} {r s u t : ℕ}
    (g : E → Columns d ℤ) (hg : ∀ e i, Cell.Simple (g e i))

/-- Toute coordonnée centrale engendrée par les commutateurs est réalisable
dans le noyau du caractère. -/
theorem commutatorImage_le_kernel (χ : (FreeGroup.lift g).range →* Circle) :
    commutatorImage g ≤
      centralImage (χ.ker.map (FreeGroup.lift g).range.subtype) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨e, f, rfl⟩
  let a := fun e => (FreeGroup.lift g).rangeRestrict (FreeGroup.of e)
  have he (e) : (a e).val = g e := FreeGroup.lift_apply_of
  have hc : ⁅a e, a f⁆ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have hx : ⁅g e, g f⁆ ∈ χ.ker.map (FreeGroup.lift g).range.subtype := by
    refine ⟨_,hc,?_⟩
    rw [map_commutatorElement]
    change ⁅(a e).val, (a f).val⁆ = _
    rw [he,he]
  refine ⟨⟨_,hx⟩, ?_, rfl⟩
  funext i
  exact Xor4.cell_bracket_a (g e i) (g f i)

theorem kills_central (χ : (FreeGroup.lift g).range →* Circle)
    (w : (FreeGroup.lift g).range) (hw : first w.val = 0)
    (hc : second w.val ∈ commutatorImage g) : χ w = 1 := by
  obtain ⟨x,hx,hx'⟩ := commutatorImage_le_kernel g χ hc
  have he : x.val = w.val := columns_ext (hx.trans hw.symm) hx'
  obtain ⟨y,hy,hy'⟩ := x.property
  have h : y = w := Subtype.ext (hy'.trans he)
  exact MonoidHom.mem_ker.mp (h ▸ hy)

include hg in
theorem refined_kernel (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (commutatorImage g) u)
    (hr : r ∣ t) (hu₁ : u ∣ t*s) (hu₂ : u ∣ t*t)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ r = 1)
    (x : (FreeGroup.lift g).range) (hx : reduce d (t*s) x.val = 1) :
    χ x = 1 := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (reduction_kernel_iff _ _).mp hx
  obtain ⟨y, hy⟩ := hA _ (Nat.mul_pos ht hs).ne' a ⟨x, ha⟩
  obtain ⟨z, hz, hz'⟩ := dilation_lift g hg t χ y
  have he : first x.val = first z.val := by rw [ha, hz, first_dilation, hy, ← mul_smul]
  let w := x * z⁻¹
  have hw : first w.val = 0 := by
    rw [show w = x * z⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      first_mul_inv, he, sub_self]
  obtain ⟨α,hα⟩ := hu₁
  obtain ⟨β,hβ⟩ := hu₂
  have hw' : second w.val = u • (α • c - β • second y.val) := by
    rw [show w = x * z⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      second_mul_inv he, hz, second_dilation, hc, ← mul_smul t t, hα, hβ,
      smul_sub, ← mul_smul u α, ← mul_smul u β]
  have hw'' : second w.val ∈ commutatorImage g := by
    rw [hw']
    apply hC (2*u) (Nat.mul_ne_zero (by decide) hu.ne')
    rw [mul_smul]
    exact twice_central_mem g hg ⟨w, hw, hw'⟩
  have hk := kills_central g χ w hw hw''
  have hx' : x = w * z := (inv_mul_cancel_right x z).symm
  have hk' : χ z = 1 := by
    obtain ⟨l,hl⟩ := hr
    rw [hz', hl, pow_mul, hχ, one_pow]
  rw [hx', map_mul, hk, hk', one_mul]

include hg in
theorem lcm_character (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (commutatorImage g) u)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ r = 1) :
    ∃ η : (FreeGroup.lift g).range.map (reduce d (r.lcm u*s)) →* Circle,
      ∀ x, η ((reduce d (r.lcm u*s)).subgroupMap (FreeGroup.lift g).range x) = χ x := by
  have ht := Nat.lcm_pos hr hu
  have hd := Nat.dvd_lcm_right r u
  exact descend _ χ (refined_kernel g hg hs ht hu hA hC (Nat.dvd_lcm_left r u)
    (dvd_mul_of_dvd_left hd s) (dvd_mul_of_dvd_left hd _) χ hχ)

include hg in
/-- Si u est impair, le centre pur coïncide avec l'image des commutateurs.
L'égalité se voit par la différence de u et d'un multiple pair. -/
theorem odd_commutator_clears (hC : Clears (commutatorImage g) u) (hu : Odd u)
    (w : (FreeGroup.lift g).range) (hw : first w.val = 0) :
    second w.val ∈ commutatorImage g := by
  have h₂ : (2:ℕ) • second w.val ∈ commutatorImage g :=
    twice_central_mem g hg ⟨w,hw,rfl⟩
  have hc := hC 2 (by decide) _ h₂
  obtain ⟨l,hl⟩ := hu
  have hm := (commutatorImage g).nsmul_mem h₂ l
  rw [← mul_smul, Nat.mul_comm l] at hm
  rw [hl, add_smul, one_smul] at hc
  exact (commutatorImage g).add_mem_cancel_left hm |>.mp hc

include hg in
theorem odd_kernel (hr : 0 < r) (hs : 0 < s) (hu : Odd u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (commutatorImage g) u)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ r = 1)
    (x : (FreeGroup.lift g).range) (hx : reduce d (r*s) x.val = 1) :
    χ x = 1 := by
  obtain ⟨⟨a, ha⟩, _⟩ := (reduction_kernel_iff _ _).mp hx
  obtain ⟨y, hy⟩ := hA _ (Nat.mul_pos hr hs).ne' a ⟨x, ha⟩
  have he : first x.val = first (y^r).val := by
    rw [ha, Subgroup.coe_pow, first_pow, hy, ← mul_smul]
  let w := x * (y^r)⁻¹
  have hw : first w.val = 0 := by
    rw [show w = x * (y^r)⁻¹ from rfl, Subgroup.coe_mul, Subgroup.coe_inv,
      first_mul_inv, he, sub_self]
  have hk := kills_central g χ w hw (odd_commutator_clears g hg hC hu w hw)
  have hx' : x = w * y^r := (inv_mul_cancel_right x (y^r)).symm
  rw [hx', map_mul, hk, map_pow, hχ, one_mul]

include hg in
theorem short_binary_character {c : ℕ} (hs : 0 < s) (hu : 0 < u)
    (hA : Clears (firstImage (FreeGroup.lift g).range) s)
    (hC : Clears (commutatorImage g) u)
    (hs' : 2*s ≤ 2^c) (hu' : u*s ≤ 2^c)
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃ η : (FreeGroup.lift g).range.map (reduce d (2^c)) →* Circle,
      ∀ x, η ((reduce d (2^c)).subgroupMap (FreeGroup.lift g).range x) = χ x := by
  by_cases ho : Odd u
  · have h₂ : (0:ℕ) < 2 := by decide
    exact binary_character (Nat.mul_pos h₂ hs) hs' χ hχ
      (odd_kernel g hg h₂ hs ho hA hC χ hχ)
  · have he : 2 ∣ u := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    exact binary_character (Nat.mul_pos hu hs) hu' χ hχ
      (refined_kernel g hg hs hu hu hA hC he (dvd_mul_right _ _) (dvd_mul_right _ _) χ hχ)

/-- Au plus un générateur. Une seule coordonnée égale à un détecte toutes
ses puissances. Le cas où tout est trivial comprend la famille vide. -/
theorem one_column_kernel [Subsingleton E] (hp : ∀ e i, IsPoint (g e i))
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ 2 = 1)
    (x : (FreeGroup.lift g).range) (hx : reduce d 2 x.val = 1) : χ x = 1 := by
  let ρ := FreeGroup.lift g
  by_cases hall : ∀ e i, g e i = 1
  · have he : ρ = 1 := by
      apply FreeGroup.ext_hom
      intro e
      rw [show ρ (FreeGroup.of e) = g e from FreeGroup.lift_apply_of]
      exact funext (hall e)
    have hxe : x = 1 := by
      apply Subtype.ext
      obtain ⟨w, hw⟩ := x.property
      rw [← hw]
      exact DFunLike.congr_fun he w
    rw [hxe,map_one]
  push Not at hall
  obtain ⟨e,i,hi⟩ := hall
  obtain ⟨j,hj⟩ := (hp e i).resolve_left hi
  let z := χ (ρ.rangeRestrict (FreeGroup.of e))
  have hz : z ^ 2 = 1 := hχ _
  have hom (w : FreeGroup E) :
      χ (ρ.rangeRestrict w) = z ^ (ρ w i).a j := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of a =>
      rw [Subsingleton.elim a e, show ρ (FreeGroup.of e) = g e from FreeGroup.lift_apply_of,
        hj]
      simp [Xor4.letter, z]
    | inv_of a ih =>
      rw [map_inv, map_inv, ih, map_inv, Pi.inv_apply, Cell.a_inv, zpow_neg]
    | mul a b ha hb =>
      rw [map_mul, map_mul, ha, hb, map_mul, Pi.mul_apply, Cell.a_mul, zpow_add]
  obtain ⟨⟨a, ha⟩, _⟩ := (reduction_kernel_iff _ _).mp hx
  obtain ⟨w, hw⟩ := ρ.rangeRestrict_surjective x
  have he : χ x = z ^ (x.val i).a j := by rw [← hw]; exact hom w
  have hc : (x.val i).a j = (2:ℤ) * a i j := by
    simpa only [first, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] using
      congrFun (congrFun ha i) j
  rw [he, hc, zpow_mul, show z ^ (2 : ℤ) = 1 by simpa using hz, one_zpow]

/-- Nombre de bits par coordonnée avec n générateurs après pointage. -/
def shortBits (n : ℕ) := max 1 ((n+1).choose 2)

/-- Version uniforme, y compris les petites tables. Pour N clauses, la
suppression d'une colonne de base donne n = N-1 générateurs. -/
theorem binary_uniform {n : ℕ} (g : Fin n → Columns d ℤ)
    (hp : ∀ e i, IsPoint (g e i))
    (χ : (FreeGroup.lift g).range →* Circle) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃ η : (FreeGroup.lift g).range.map (reduce d (2^shortBits n)) →* Circle,
      ∀ x, η ((reduce d (2^shortBits n)).subgroupMap (FreeGroup.lift g).range x) = χ x := by
  by_cases hn : 2 ≤ n
  · obtain ⟨s,hs,hb,hs'⟩ := sparse_clear _ (norm_first g hp)
    obtain ⟨u,hu,hu',hc⟩ := sparse_clear _ (norm_second g hp)
    rw [Fintype.card_fin] at hb
    rw [pair_card] at hu'
    have hlarge : n+1 ≤ shortBits n := by
      apply le_trans _ (le_max_right _ _)
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
      exact Nat.add_le_add_left (Nat.choose_pos hn) _
    apply short_binary_character g (fun e i => (hp e i).simple) hs hu _ _ _ _ χ hχ
    · rw [first_eq_columns]
      exact flat_clears _ hs'
    · rw [commutator_eq_upper]
      exact flat_clears _ hc
    · rw [mul_comm]
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hlarge)
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ hb
    · rw [mul_comm]
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (le_max_right 1 ((n+1).choose 2)))
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add]
      exact Nat.mul_le_mul hb hu'
  · let _ : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
    have hm : 2 ≤ 2^shortBits n := by
      simpa only [pow_one, shortBits] using Nat.pow_le_pow_right (by decide : 0 < 2)
        (le_max_left 1 ((n+1).choose 2))
    exact binary_character (by decide : 0 < 2) hm χ hχ (one_column_kernel g hp χ hχ)

#print axioms refined_kernel
#print axioms lcm_character
#print axioms odd_kernel
#print axioms short_binary_character
#print axioms binary_uniform

end Xor4.Quantum.ClassTwo

namespace Xor4.Point
open Quantum Quantum.ClassTwo

variable {n : ℕ} {Q : Fin 4 → Type} (q : (i : Player) → Fin (n+1) → Q i)

/-- Pour une table binaire valide à N = n+1 lignes, le module uniforme
2^(max 1 (N.choose 2)) suffit après pointage. -/
theorem short_binary_model (t : Fin (n+1) → ZMod 2) (ht : Valid q t) :
    Model q t (2^shortBits n) := by
  let d := fun _ : Player => n
  let m := 2^shortBits n
  let good (H : Subgroup (Columns d ℤ)) :=
    ∀ χ : H →* Circle, (∀ x, χ x ^ 2 = 1) →
      ∃ η : H.map (ClassTwo.reduce d m) →* Circle,
        ∀ x, η ((ClassTwo.reduce d m).subgroupMap H x) = χ x
  have hh : good (FreeGroup.lift (columns q)).range := by
    rw [trim_range (columns q) (columns_last q)]
    exact binary_uniform (fun e : Fin n => columns q e.castSucc) (fun e => isPoint q e.castSucc)
  obtain ⟨η,he,hη⟩ := character_of_relations (columns q) (fun e => t e - t (Fin.last n))
    (pointed_relations q t ht)
  exact of_character q t _ η he (hh η hη)

#print axioms short_binary_model
end Xor4.Point

namespace Xor4
open Quantum Quantum.ClassTwo Communication Point
variable {n : ℕ} {Q : Player → Type}

/-- Si c est le nombre de paires de clauses, la réponse binaire requiert
au plus 1+c² qubits par joueur et la communication totale au plus 4c² bits. -/
theorem short_binary_resources (q : (i : Player) → Fin (n+1) → Q i)
    (t : Fin (n+1) → ZMod 2) (ht : Valid q t) :
    TensorSmall q t (2^(1 + (volume n)^2)) ∧ TalkSmall q t (4 * (volume n)^2) := by
  classical
  let m := 2^shortBits n
  let G := Cell n (ZMod m)
  let L : (i : Player) → Q i → G := fun i x => Cell.reduce n m (alphabet q i x)
  have heq : shortBits n * volume n = (volume n)^2 := by
    change max 1 (volume n) * volume n = _
    by_cases h : volume n = 0
    · simp [h]
    · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr h), sq]
  have size : Fintype.card G ≤ 2 ^ (volume n)^2 := by
    change Fintype.card (Cell n (ZMod m)) ≤ _
    rw [Cell.card, show n + n.choose 2 = volume n by
      rw [volume,Nat.choose_succ_succ n 1,Nat.choose_one_right]]
    unfold m
    rw [← pow_mul, heq]
  obtain ⟨H,χ,hg,hχ⟩ := short_binary_model q t ht
  have hh : ∀ e, (fun i => L i (q i e)) ∈ H := hg
  have he : ∀ e, χ ⟨fun i => L i (q i e), hh e⟩ = ZMod.toCircle (t e - t (Fin.last n)) := hχ
  constructor
  · obtain ⟨v,P,hv,hP,hz⟩ := projective_strategy (G := fun _ => G) q L t (Fin.last n) χ hh he
    refine ⟨fun _ => ZMod 2 × G,fun _ => inferInstance,fun _ => inferInstance,
      v,P, fun _ => ?_,hv,hP,hz⟩
    rw [Fintype.card_prod,ZMod.card,pow_add,pow_one]
    exact Nat.mul_le_mul_left 2 size
  · obtain ⟨D,hD⟩ := exact_protocol (G := fun _ => G) q L t (Fin.last n) χ hh he
    exact efficient_code q t (sendProduct (G := fun _ => G) L) D hD size

theorem short_resources_iff [∀ i, Fintype (Q i)] (q : (i : Player) → Fin (n+1) → Q i)
    (t : Fin (n+1) → ZMod 2) (p : Fin (n+1) → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (commutingValue q t p = 1 ↔ TensorSmall q t (2^(1 + (volume n)^2))) ∧
    (commutingValue q t p = 1 ↔ TalkSmall q t (4 * (volume n)^2)) := by
  have f := finite_dimension q t p hp ht
  have e := f.trans (perfect_iff_valid q t)
  exact ⟨⟨fun h => (short_binary_resources q t (e.mp h)).1,
            fun h => f.mpr h.perfect⟩,
         ⟨fun h => (short_binary_resources q t (e.mp h)).2,
            fun h => e.mpr ((interactive_valid q t).mp h.interactive)⟩⟩

#print axioms short_binary_resources
#print axioms short_resources_iff

end Xor4
