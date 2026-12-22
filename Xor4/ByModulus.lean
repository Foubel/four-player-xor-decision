import Xor4.Uniform
import Xor4.Runner
import Xor4.TensorValue

/-! A second executable decision algorithm with modulus specified by the
number of input columns and the answer alphabet. All tests are uniform in
the weights as long as every row has positive probability. -/
namespace Xor4.Modular
open Quantum Quantum.ClassTwo Communication
variable {n m r : ℕ} {d : Fin 4 → ℕ}

def reduceTable (g : Fin n → Columns d ℤ) (m : ℕ) :=
  (ClassTwo.reduce d m) ∘ g

theorem reduced_iff [NeZero m] [NeZero r]
    (g : Fin n → Columns d ℤ) (t : Fin n → ZMod r)
    (kill : ∀ χ : (FreeGroup.lift g).range →* Circle, (∀ x, χ x ^ r = 1) →
      ∀ x : (FreeGroup.lift g).range, ClassTwo.reduce d m x.val = 1 → χ x = 1) :
    accepts (reduceTable g m) t = true ↔ Algorithm.accepts g t = true := by
  rw [accepts_iff, Algorithm.accepts_iff]
  have e : FreeGroup.lift (reduceTable g m) = (ClassTwo.reduce d m).comp (FreeGroup.lift g) := by
    apply FreeGroup.ext_hom; intro x
    simp [reduceTable]
  rw [e]
  refine ⟨fun h w hw => h _ (by rw [MonoidHom.comp_apply,hw,map_one]),?_⟩
  intro h w hw
  obtain ⟨χ,hχ,hχ'⟩ := character_of_relations g t (fun w h' => h w h')
  have hp := kill χ hχ' ((FreeGroup.lift g).rangeRestrict w) hw
  let f : FreeGroup (Fin n) →* Circle :=
    ZMod.toCircle.toMonoidHom.comp (score t)
  have he : f = χ.comp (FreeGroup.lift g).rangeRestrict := by
    apply FreeGroup.ext_hom; intro j
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hχ j]
    change ZMod.toCircle ((score t) (FreeGroup.of j)).toAdd = _
    simp [score]
  change ((χ.comp (FreeGroup.lift g).rangeRestrict) w) = 1 at hp
  rw [← he] at hp
  have he' : (score t w).toAdd = 0 := by
    apply ZMod.injective_toCircle
    rw [AddChar.map_zero_eq_one]
    exact hp
  exact congrArg Multiplicative.ofAdd he'

def viaModulus (q : (i : Player) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :=
  accepts (reduceTable (Algorithm.letterColumns q) (budget n r)) t

theorem viaModulus_eq [NeZero r]
    (q : (i : Player) → Fin n → Fin (d i)) (t : Fin n → ZMod r) :
    viaModulus q t = Algorithm.decideGame q t := by
  have : NeZero (budget n r) := ⟨(pow_ne_zero _ (Nat.mul_ne_zero (by decide) (NeZero.ne r)))⟩
  apply Bool.eq_iff_iff.mpr
  exact reduced_iff (m := budget n r) (Algorithm.letterColumns q) t
    (uniform_kernel _ (fun e i => Or.inr ⟨_,rfl⟩) (NeZero.pos r))

theorem computed [NeZero n] [NeZero r]
    (q : (i : Player) → Fin n → Fin (d i)) (t : Fin n → ZMod r) (p : Fin n → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (viaModulus q t = Algorithm.runGame q t) ∧
    (viaModulus q t = true ↔ commutingValue q t p = 1) ∧
    (viaModulus q t = true ↔ TensorPerfect q t) ∧
    (viaModulus q t = true ↔ LatticeTest q t) ∧
    (viaModulus q t = true ↔ Interactive q t) := by
  rw [viaModulus_eq,Algorithm.runGame_eq]
  exact ⟨rfl,decision q t p hp ht⟩

#print axioms reduced_iff
#print axioms computed
end Xor4.Modular
