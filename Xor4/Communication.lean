import Xor4.Conditioning
import Xor4.Descent

/-!
# Relations ordonnées et communication déterministe

Le recollement conditionnel s'applique aux indicatrices de rectangles.
L'hypothèse finale autorise une couverture monochromatique par un
nombre borné de rectangles. Une partition n'est pas nécessaire.
-/

noncomputable section
namespace Xor4.Communication
open scoped BigOperators ComplexConjugate Classical
open Xor4.Quantum

variable {E I : Type} {A : I → Type} {r : ℕ} [NeZero r]

/-- Un test par lecteur sur son mot entier. -/
abbrev Tests (A : I → Type) (n : ℕ) := (i : I) → (Fin n → A i) → Prop

def inside (q : (i : I) → E → A i) {n : ℕ} (F : Tests A n) (x : Fin n → E) : Prop :=
  ∀ i, F i (q i ∘ x)

def corr [Fintype E] (q : (i : I) → E → A i) (p : E → ℝ) (t : E → ZMod r)
    {n : ℕ} (F : Tests A n) : ℂ :=
  ∑ x, if inside q F x then (iid p n x : ℂ) * mark t x else 0

/-- La fibre est représentée comme un ensemble de colonnes. Ainsi l'alphabet
de chaque question peut être arbitraire. Seul E doit être fini. -/
def key (q : (i : I) → E → A i) (M : I → Prop) (x : E) : Set E :=
  {y | ∀ i, M i → q i x = q i y}

lemma key_eq (q : (i : I) → E → A i) (M : I → Prop) (x y : E) :
    key q M x = key q M y ↔ ∀ i, M i → q i x = q i y := by
  constructor
  · intro h
    change y ∈ key q M x
    rw [h]
    exact fun _ _ => rfl
  · intro h
    ext z
    constructor
    · exact fun hz i hi => (h i hi).symm.trans (hz i hi)
    · exact fun hz i hi => (h i hi).trans (hz i hi)

abbrev Remaining (M : I → Prop) := {i : I // ¬M i} × Bool

abbrev doubled (A : I → Type) (M : I → Prop) (i : Remaining M) : Type := A i.1.val

def duplicate (q : (i : I) → E → A i) (M : I → Prop) (i : Remaining M)
    (x : E × E) : doubled A M i :=
  if i.2 then q i.1.val x.1 else q i.1.val x.2

def duplicateTests {n : ℕ} (F : Tests A n) (M : I → Prop) : Tests (doubled A M) n :=
  fun i => F i.1.val

def keep (q : (i : I) → E → A i) {n : ℕ} (F : Tests A n) (M : I → Prop)
    (x : Fin n → E) : Prop := ∀ i, ¬M i → F i (q i ∘ x)

lemma duplicate_iff (q : (i : I) → E → A i) {n : ℕ} (F : Tests A n) (M : I → Prop)
    (x : Fin n → E × E) :
    inside (duplicate q M) (duplicateTests F M) x ↔
      keep q F M (Prod.fst ∘ x) ∧ keep q F M (Prod.snd ∘ x) := by
  constructor
  · intro h
    exact ⟨fun i hi => h (⟨i,hi⟩,true), fun i hi => h (⟨i,hi⟩,false)⟩
  · rintro ⟨h₁,h₂⟩ ⟨⟨i,hi⟩,b⟩
    cases b
    · exact h₂ i hi
    · exact h₁ i hi

/-- Un pas de recollement pour tous les lecteurs choisis à la fois. -/
theorem corr_step [Fintype E] (q : (i : I) → E → A i) {p : E → ℝ} (hp : Law p)
    (t : E → ZMod r) {n : ℕ} (F : Tests A n) (M : I → Prop) :
    ‖corr q p t F‖^2 ≤
      ‖corr (duplicate q M) (glue p (key q M)) (diff t) (duplicateTests F M)‖ := by
  let c := key q M
  let K := fun x : Fin n → E => c ∘ x
  let ok := fun x : Fin n → E => ∀ i, M i → F i (q i ∘ x)
  let f := fun x : Fin n → E => if keep q F M x then mark t x else 0
  have hc (x y : Fin n → E) (h : K x = K y) : ok x ↔ ok y := by
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have he : q i ∘ x = q i ∘ y :=
      funext fun j => (key_eq q M (x j) (y j)).mp (congrFun h j) i hi
    rw [he]
  have h₁ : corr q p t F = ∑ x, if ok x then (iid p n x : ℂ) * f x else 0 := by
    refine Fintype.sum_congr _ _ fun x => ?_
    have hh : inside q F x ↔ ok x ∧ keep q F M x := by
      exact ⟨fun h => ⟨fun i _ => h i, fun i _ => h i⟩, fun h i =>
        if hi : M i then h.1 i hi else h.2 i hi⟩
    by_cases h : ok x <;> by_cases k : keep q F M x <;> simp [hh, h, k, f]
  have h₂ : corr (duplicate q M) (glue p c) (diff t) (duplicateTests F M) =
      ∑ a : (Fin n → E) × (Fin n → E), (glue (iid p n) K a : ℂ) *
        (f a.1 * conj (f a.2)) := by
    let eqv := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => E)
    refine Fintype.sum_equiv eqv _ _ fun x => ?_
    change (if inside (duplicate q M) (duplicateTests F M) x
      then (iid (glue p c) n x : ℂ) * mark (diff t) x else 0) =
      (glue (iid p n) (fun z : Fin n → E => c ∘ z) (Prod.fst ∘ x, Prod.snd ∘ x) : ℂ) *
        (f (Prod.fst ∘ x) * conj (f (Prod.snd ∘ x)))
    rw [iid_glue, duplicate_iff, mark_diff]
    have he : (fun i => ((Prod.fst ∘ x) i, (Prod.snd ∘ x) i)) = x := rfl
    rw [he]
    by_cases h : keep q F M (Prod.fst ∘ x) <;> by_cases k : keep q F M (Prod.snd ∘ x) <;>
      simp [f, h, k]
  rw [h₁, h₂]
  exact conditional_square (hp.iid n) K ok hc f

section Words

lemma evaluate_project {B G : Type} [Group G] (f : E → B) (g : B → G)
    (w : List (E × Bool)) :
    evaluate g (projectWord f w) = evaluate (fun e => g (f e)) w := by
  rw [evaluate, evaluate, projectWord, List.map_map]
  rfl

omit [NeZero r] in
lemma total_trivial (w : List (E × Bool)) (h : evaluate (FreeGroup.of : E → FreeGroup E) w = 1)
    (t : E → ZMod r) : total t w = 0 := by
  have hh := evaluate_of_free id (fun e => Multiplicative.ofAdd (t e)) w h
  change evaluate (fun e => Multiplicative.ofAdd (t e)) w = 1 at hh
  rw [← lift_evaluate, lift_total] at hh
  exact congrArg Multiplicative.toAdd hh

omit [NeZero r] in
lemma balanced {B : Type} (q : E → B) (w : List (E × Bool))
    (h : evaluate (fun e => FreeGroup.of (q e)) w = 1) (b : ZMod r) :
    total (fun _ => b) w = 0 := by
  have hh := evaluate_of_free q (fun _ => Multiplicative.ofAdd b) w h
  change evaluate (fun _ => Multiplicative.ofAdd b : E → _) w = 1 at hh
  rw [← lift_evaluate, lift_total] at hh
  exact congrArg Multiplicative.toAdd hh

omit [NeZero r] in
lemma total_diff (t : E → ZMod r) (v : List ((E × E) × Bool)) :
    total (diff t) v = total t (projectWord Prod.fst v) - total t (projectWord Prod.snd v) := by
  induction v with
  | nil => simp [total, projectWord]
  | cons a v ih =>
    rw [total_cons, ih]
    cases a with
    | mk x b =>
      cases b <;> simp only [projectWord, List.map_cons, total_cons, charge, diff,
        Bool.false_eq_true, ite_false, ite_true] <;> abel

theorem terminal_lt [Fintype E] {p : E → ℝ} (hp : Law p) (t : E → ZMod r)
    (w : List (E × Bool)) (hpos : ∀ a ∈ w, 0 < p a.1)
    (hbal : ∀ b : ZMod r, total (fun _ => b) w = 0) (hbad : total t w ≠ 0) :
    ‖∑ x, (p x : ℂ) * root (t x)‖ < 1 := by
  by_contra! h
  have hm := mean_rigid hp t h
  have hw : w ≠ [] := by
    rintro rfl
    exact hbad rfl
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
  have hc (z) (hz : z ∈ w) : t z.1 = t a.1 :=
    ZMod.injective_stdAddChar ((hm _ (hpos z hz)).trans (hm _ (hpos a ha)).symm)
  apply hbad
  rw [← hbal (t a.1)]
  unfold total
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [charge, hc z hz]

end Words

def Decays [Fintype E] (q : (i : I) → E → A i) (p : E → ℝ) (t : E → ZMod r) : Prop :=
  ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (F : Tests A n), ‖corr q p t F‖ ^ k ≤ ρ ^ n

lemma Decays.prev [Fintype E] (q : (i : I) → E → A i) {p : E → ℝ} (hp : Law p)
    (t : E → ZMod r) (M : I → Prop)
    (h : Decays (duplicate q M) (glue p (key q M)) (diff t)) : Decays q p t := by
  obtain ⟨k, ρ, hk, hρ, hlt, hu⟩ := h
  refine ⟨2*k, ρ, Nat.mul_pos (by decide) hk, hρ, hlt, ?_⟩
  intro n F
  rw [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (corr_step q hp t F M) k).trans (hu _ _)

/-- Itération sur le rang du profil maximal. Les tests peuvent changer avec
la longueur et le nombre de lecteurs peut augmenter après une étape. -/
theorem descent_bound (D : Descent) (b : ℕ) :
    ∀ {E I : Type} {A : I → Type} [Fintype E] [Fintype I]
      (q : (i : I) → E → A i) (p : E → ℝ) (t : E → ZMod r) (w : List (E × Bool)),
      Law p → (∀ a ∈ w, 0 < p a.1) →
      (∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1) →
      (∀ z : ZMod r, total (fun _ => z) w = 0) → total t w ≠ 0 →
      (∀ i, D.rank (q i) w ≤ b) → Decays q p t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro E I A fE fI q p t w hp hpos hw hbal hbad hb
    by_cases hI : Nonempty I
    · obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun i => D.rank (q i) w) Finset.univ_nonempty
      let m := D.rank (q j) w
      let M := fun i => D.rank (q i) w = m
      have hm (i : I) : D.rank (q i) w ≤ m := hmax i (Finset.mem_univ _)
      obtain ⟨v,hv₁,hv₂,hs,hr⟩ := D.step q w m hw hm ⟨j,rfl⟩
      have hpos' (a) (ha : a ∈ v) : 0 < glue p (key q M) a.1 := by
        have hx : (a.1.1,a.2) ∈ w := by
          rw [← hv₁]
          exact List.mem_map.mpr ⟨a,ha,rfl⟩
        obtain ⟨z,hz,hzy⟩ := List.mem_map.mp (hs a ha).1
        have hy : 0 < p a.1.2 := hzy ▸ hpos z hz
        exact glue_pos hp _ (hpos _ hx) hy ((key_eq q M _ _).mpr (hs a ha).2)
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
      apply Decays.prev q hp t M
      exact ih (m - 1) hmb (duplicate q M) _ _ v (hp.glue _) hpos' hw' hbal' hbad' hbound
    · have hlt := terminal_lt hp t w hpos hbal hbad
      refine ⟨1, _, Nat.one_pos, norm_nonneg _, hlt, ?_⟩
      intro n F
      have he (x : Fin n → E) : inside q F x := fun i => (hI ⟨i⟩).elim
      simp only [corr, ite_eq_left (he _), iid_mark, norm_pow, pow_one, le_refl]

theorem decay_of_relation (D : Descent) [Fintype E] [Fintype I] [Nonempty I]
    (q : (i : I) → E → A i) {p : E → ℝ} (hp : Law p) (hpos : ∀ e, 0 < p e)
    (t : E → ZMod r) {w : List (E × Bool)}
    (hw : ∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1) (hbad : total t w ≠ 0) :
    Decays q p t := by
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => D.rank (q i) w) Finset.univ_nonempty
  exact descent_bound D _ q p t w hp (fun _ _ => hpos _) hw (balanced _ _ (hw j)) hbad
    (fun i => hmax i (Finset.mem_univ _))

/-- Une couverture par un nombre constant de rectangles monochromatiques.
Un chevauchement est permis. La promesse est déjà intégrée via q. -/
def BoundedCover (q : (i : I) → E → A i) (t : E → ZMod r) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ (R : Fin C → Tests A n) (z : Fin C → ZMod r),
    (∀ x : Fin n → E, ∃ j, inside q (R j) x) ∧
    ∀ j (x : Fin n → E), inside q (R j) x → (∑ i, t (x i)) = z j

variable {Q : Player → Type}

omit [NeZero r] in
theorem protocol_cover (q : (i : Player) → E → Q i) (t : E → ZMod r)
    (h : FiniteProtocol q t) : BoundedCover q t := by
  obtain ⟨M, fM, send, D, hD⟩ := h
  let e := Fintype.equivFin ((i : Player) → M i)
  refine ⟨_, fun n => ⟨fun j i x => send i (List.ofFn x) = e.symm j i,
    fun j => D n (e.symm j), ?_, ?_⟩⟩
  · intro x
    let a := fun i => send i (List.ofFn (q i ∘ x))
    refine ⟨e a, fun i => ?_⟩
    exact congrFun (e.symm_apply_apply a).symm i
  · intro j x hj
    have hh := hD (List.ofFn x)
    simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply] at hh
    rw [← hh]
    exact congrArg (D n) (funext hj)

lemma mono_corr [Fintype E] (q : (i : I) → E → A i) {p : E → ℝ} (hp : Law p)
    (t : E → ZMod r) {n : ℕ} (F : Tests A n) (z : ZMod r)
    (h : ∀ x : Fin n → E, inside q F x → (∑ i, t (x i)) = z) :
    ‖corr q p t F‖ = ∑ x, if inside q F x then iid p n x else 0 := by
  let W := fun x => if inside q F x then iid p n x else 0
  have hw : 0 ≤ ∑ x, W x :=
    Finset.sum_nonneg fun x _ => ite_nonneg ((hp.iid _).nn x) le_rfl
  have he : corr q p t F = ((∑ x, W x : ℝ) : ℂ) * root z := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Fintype.sum_congr _ _ fun x => ?_
    by_cases hx : inside q F x
    · simp [hx, mark, h _ hx, W]
    · simp [hx, W]
  rw [he, norm_mul, norm_root, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]

theorem no_cover_of_decay [Fintype E] (q : (i : I) → E → A i) {p : E → ℝ}
    (hp : Law p) (t : E → ZMod r) (hd : Decays q p t) (h : BoundedCover q t) : False := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨k,ρ,_,_,hlt,hb⟩ := hd
  let δ : ℝ := 1 / ((C : ℝ)+1)
  have hδ : 0 < δ := by unfold δ ; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hδ k) hlt
  obtain ⟨R,z,hR,hz⟩ := hC n
  have hu (j : Fin C) : ‖corr q p t (R j)‖ ≤ δ := by
    by_contra! hgt
    exact (not_lt_of_ge ((pow_le_pow_left₀ hδ.le hgt.le k).trans (hb n (R j)))) hn
  have hl : 1 ≤ ∑ j, ‖corr q p t (R j)‖ := by
    simp only [mono_corr q hp t _ _ (hz _)]
    rw [Finset.sum_comm, ← (hp.iid n).total]
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨j,hj⟩ := hR x
    have hnn (i : Fin C) (_ : i ∈ Finset.univ) :
        0 ≤ if inside q (R i) x then iid p n x else 0 :=
      ite_nonneg ((hp.iid n).nn x) le_rfl
    simpa only [ite_eq_left hj] using Finset.single_le_sum hnn (Finset.mem_univ j)
  have hlt' : (∑ _ : Fin C, δ) < 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold δ
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul]
    exact lt_add_one _
  exact (not_lt_of_ge (hl.trans (Finset.sum_le_sum fun j _ => hu j))) hlt'

theorem cover_necessary (D : Descent) [Fintype E] [Nonempty E] [Fintype I] [Nonempty I]
    (q : (i : I) → E → A i) (t : E → ZMod r) (h : BoundedCover q t) :
    ∀ w : FreeGroup E, (∀ i, FreeGroup.map (q i) w = 1) →
      FreeGroup.lift (fun e => Multiplicative.ofAdd (t e)) w = 1 := by
  let p := fun _ : E => (Fintype.card E : ℝ)⁻¹
  have hc : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (e) : 0 < p e := inv_pos.mpr hc
  have hl : Law p := by
    refine ⟨fun e => (hp e).le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  intro w
  refine Quot.inductionOn w ?_
  intro v hv
  have hv' (i : I) : evaluate (fun e => FreeGroup.of (q i e)) v = 1 := by
    rw [← lift_evaluate]
    simpa only [FreeGroup.map_eq_lift, Function.comp_def, FreeGroup.quot_mk_eq_mk] using hv i
  have ht : total t v = 0 := by
    by_contra ht'
    exact no_cover_of_decay q hl t (decay_of_relation D q hl hp t hv' ht') h
  rw [FreeGroup.quot_mk_eq_mk, lift_total, ht]
  rfl

theorem protocol_necessary (D : Descent) [Fintype E] [Nonempty E]
    (q : (i : Player) → E → Q i) (t : E → ZMod r) (h : FiniteProtocol q t) :
    ∀ w : FreeGroup E, (∀ i, FreeGroup.map (q i) w = 1) →
      FreeGroup.lift (fun e => Multiplicative.ofAdd (t e)) w = 1 :=
  cover_necessary D q t (protocol_cover q t h)

/-- Le protocole simultané de coût borné suffit à forcer toutes les relations
libres, sans hypothèse sur le module au-delà de sa non-nullité. -/
theorem finiteProtocol_necessary [Fintype E] [Nonempty E]
    (q : (i : Player) → E → Q i) (t : E → ZMod r) (h : FiniteProtocol q t) :
    ∀ w : FreeGroup E, (∀ i, FreeGroup.map (q i) w = 1) →
      FreeGroup.lift (fun e => Multiplicative.ofAdd (t e)) w = 1 :=
  protocol_necessary descent q t h

section Talks


/-! ## Protocoles interactifs déterministes

Un nœud peut choisir son lecteur et sa question binaire en fonction de
toute la transcription précédente. Une feuille autorise encore une sortie
privée de l'un des lecteurs. La profondeur compte les seuls bits échangés.
-/

variable {E I : Type} {A : I → Type} {r n b : ℕ}

inductive Talk (A : I → Type) (r n : ℕ) : ℕ → Type where
  | leaf {b : ℕ} (i : I) (out : (Fin n → A i) → ZMod r) : Talk A r n b
  | ask {b : ℕ} (i : I) (test : (Fin n → A i) → Bool)
      (next : Bool → Talk A r n b) : Talk A r n (b+1)

def Talk.run (q : (i : I) → E → A i) (x : Fin n → E) {b : ℕ} :
    Talk A r n b → ZMod r
  | .leaf i out => out (q i ∘ x)
  | .ask i test next => (next (test (q i ∘ x))).run q x

def Interactive (q : (i : I) → E → A i) (t : E → ZMod r) : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, ∃ T : Talk A r n b, ∀ x : Fin n → E, T.run q x = ∑ i, t (x i)

abbrev Transcript (b r : ℕ) := (Fin b → Bool) × ZMod r

theorem Talk.rectangles (q : (i : I) → E → A i) (T : Talk A r n b) :
    ∃ R : Transcript b r → Tests A n,
      (∀ x, ∃ u, inside q (R u) x) ∧
      ∀ u x, inside q (R u) x → T.run q x = u.2 := by
  induction T with
  | @leaf b i out =>
    refine ⟨fun u j y => ∀ h : j = i, out (h ▸ y) = u.2, ?_, ?_⟩
    · intro x
      refine ⟨(fun _ => false, out (q i ∘ x)), ?_⟩
      intro j h
      subst j
      rfl
    · exact fun _ _ h => h i rfl
  | @ask b i test next ih =>
    choose R hr using ih
    refine ⟨fun u j y => (∀ h : j = i, test (h ▸ y) = u.1 0) ∧
        R (u.1 0) (Fin.tail u.1, u.2) j y, ?_, ?_⟩
    · intro x
      let a := test (q i ∘ x)
      obtain ⟨⟨v,z⟩,hv⟩ := (hr a).1 x
      refine ⟨(Fin.cons a v, z), fun j => ⟨?_, ?_⟩⟩
      · intro h
        subst j
        exact (Fin.cons_zero (α := fun _ : Fin (b+1) => Bool) a v).symm
      · simp only [Fin.cons_zero, Fin.tail_cons]
        exact hv j
    · intro u x h
      have he : test (q i ∘ x) = u.1 0 := (h i).1 rfl
      rw [Talk.run, he]
      exact (hr _).2 (Fin.tail u.1, u.2) x (fun j => (h j).2)

theorem interactive_cover [NeZero r] (q : (i : I) → E → A i) (t : E → ZMod r)
    (h : Interactive q t) : BoundedCover q t := by
  obtain ⟨b,hb⟩ := h
  let e := Fintype.equivFin (Transcript b r)
  refine ⟨Fintype.card (Transcript b r), fun n => ?_⟩
  obtain ⟨T, ht⟩ := hb n
  obtain ⟨R,hr,hz⟩ := T.rectangles q
  refine ⟨fun j => R (e.symm j), fun j => (e.symm j).2, ?_, ?_⟩
  · intro x
    obtain ⟨u,hu⟩ := hr x
    exact ⟨e u, by simpa only [e.symm_apply_apply] using hu⟩
  · exact fun j x hx => (ht x).symm.trans (hz _ _ hx)

variable {Q : Player → Type}

abbrev BitRequest (Q : Player → Type) (n : ℕ) := Σ i : Player, (Fin n → Q i) → Bool

def BitRequest.read (q : (i : Player) → E → Q i) (x : Fin n → E)
    (u : BitRequest Q n) : Bool := u.2 (q u.1 ∘ x)

/-- Exécution d'une liste fixe de tests locaux suivie d'un décodage public. -/
lemma fixed_queries (q : (i : Player) → E → Q i)
    (requests : Fin b → BitRequest Q n) (D : (Fin b → Bool) → ZMod r) :
    ∃ T : Talk Q r n b, ∀ x : Fin n → E,
      T.run q x = D (fun j => (requests j).read q x) := by
  induction b with
  | zero =>
    refine ⟨.leaf 0 (fun _ => D (fun _ => false)), fun x => ?_⟩
    rw [Talk.run]
    exact congrArg D (funext fun j => Fin.elim0 j)
  | succ b ih =>
    have hh := fun a : Bool => ih (Fin.tail requests) (fun u => D (Fin.cons a u))
    choose T ht using hh
    refine ⟨.ask (requests 0).1 (requests 0).2 T, ?_⟩
    intro x
    rw [Talk.run, ht]
    exact congrArg D (Fin.cons_self_tail (fun j => (requests j).read q x))

/-- Encodage univoque, sans prétention d'économie, de chaque message par les
bits d'égalité aux lettres de son alphabet. -/
theorem finite_interactive (q : (i : Player) → E → Q i) (t : E → ZMod r)
    (h : FiniteProtocol q t) : Interactive q t := by
  obtain ⟨M, fM, send, D, hD⟩ := h
  let e := Fintype.equivFin (Σ i, M i)
  let code := fun a : ((i : Player) → M i) =>
    fun j => decide (a (e.symm j).1 = (e.symm j).2)
  have hc : Function.Injective code := by
    intro a b hab
    funext i
    have hh := congrFun hab (e ⟨i,b i⟩)
    unfold code at hh
    rw [e.symm_apply_apply] at hh
    simpa using hh
  let _ : Nonempty ((i : Player) → M i) := ⟨fun i => send i []⟩
  refine ⟨Fintype.card (Σ i, M i), fun n => ?_⟩
  let req := fun j => (⟨(e.symm j).1, fun y =>
    decide (send (e.symm j).1 (List.ofFn y) = (e.symm j).2)⟩ : BitRequest Q n)
  obtain ⟨T,hT⟩ := fixed_queries q req (fun u => D n (Function.invFun code u))
  refine ⟨T, fun x => ?_⟩
  rw [hT]
  let a := fun i => send i (List.ofFn (q i ∘ x))
  change D n (Function.invFun code (code a)) = _
  rw [Function.leftInverse_invFun hc a]
  simpa only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply, a] using
    hD (List.ofFn x)

theorem cover_finite (q : (i : Player) → E → Q i) (t : E → ZMod r)
    (h : BoundedCover q t) : FiniteProtocol q t := by
  obtain ⟨C,hC⟩ := h
  choose R z hz using hC
  let send := fun i (y : List (Q i)) (j : Fin C) =>
    decide (∃ (n : ℕ) (x : Fin n → Q i), List.ofFn x = y ∧ R n j i x)
  have he (n : ℕ) (i : Player) (x : Fin n → Q i) (j : Fin C) :
      send i (List.ofFn x) j = true ↔ R n j i x := by
    unfold send
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨m,y,hy,hr⟩
      have hm : m = n := by simpa using congrArg List.length hy
      subst m
      have hxy := List.ofFn_injective hy
      exact hxy ▸ hr
    · exact fun hh => ⟨n,x,rfl,hh⟩
  let good := fun (a : Player → Fin C → Bool) j => ∀ i, a i j = true
  let D := fun n a => if h : ∃ j, good a j then z n (Classical.choose h) else 0
  refine ⟨fun _ => Fin C → Bool, fun _ => inferInstance, send, D, fun w => ?_⟩
  suffices ∀ n (x : Fin n → E),
      D (List.ofFn x).length (fun i => send i ((List.ofFn x).map (q i))) =
        ((List.ofFn x).map t).sum by
    simpa only [List.ofFn_get] using this w.length w.get
  intro n x
  simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  let a := fun i => send i (List.ofFn (q i ∘ x))
  have hg (j : Fin C) : good a j ↔ inside q (R n j) x :=
    forall_congr' fun i => he n i _ j
  have hh : ∃ j, good a j := by
    obtain ⟨j,hj⟩ := (hz n).1 x
    exact ⟨j, (hg j).mpr hj⟩
  change D n a = _
  unfold D
  rw [dite_eq_left hh]
  exact ((hz n).2 _ x ((hg _).mp (Classical.choose_spec hh))).symm

theorem interactive_iff_finite [NeZero r] (q : (i : Player) → E → Q i) (t : E → ZMod r) :
    Interactive q t ↔ FiniteProtocol q t :=
  ⟨fun h => cover_finite q t (interactive_cover q t h), finite_interactive q t⟩

theorem interactive_necessary [Fintype E] [Nonempty E] [NeZero r]
    (q : (i : Player) → E → Q i) (t : E → ZMod r) (h : Interactive q t) :
    ∀ w : FreeGroup E, (∀ i, FreeGroup.map (q i) w = 1) →
      FreeGroup.lift (fun e => Multiplicative.ofAdd (t e)) w = 1 :=
  cover_necessary descent q t (interactive_cover q t h)

end Talks

#print axioms corr_step
#print axioms descent_bound
#print axioms cover_necessary
#print axioms finiteProtocol_necessary

#print axioms Talk.rectangles
#print axioms interactive_iff_finite
#print axioms interactive_necessary

end Xor4.Communication
