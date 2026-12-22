import Xor4

/-! Binary refutations by positive words and deletion of adjacent equal letters.
The same alternating signs work simultaneously in every projection. -/
namespace Xor4.BinaryBridge

variable {A B E : Type} {Q : Fin 4 → Type}

/-- Exactly those positive words which can be emptied by deleting adjacent
pairs of equal letters, at arbitrary positions. -/
inductive Cancels : List A → Prop
  | nil : Cancels []
  | pair (u v : List A) (a : A) (h : Cancels (u ++ v)) :
      Cancels (u ++ a :: a :: v)

theorem Cancels.even {w : List A} (h : Cancels w) : Even w.length := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | pair u v a _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp only [List.length_append, List.length_cons] at hk ⊢
    omega

def alternating : Bool → List A → List (A × Bool)
  | _, [] => []
  | b, x :: xs => (x,b) :: alternating (!b) xs

@[simp] theorem erase_alternating (b : Bool) (w : List A) :
    (alternating b w).map Prod.fst = w := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => simp [alternating, ih]

theorem alternating_map (f : A → B) (b : Bool) (w : List A) :
    FreeGroup.map f (FreeGroup.mk (alternating b w)) =
      FreeGroup.mk (alternating b (w.map f)) := by
  rw [FreeGroup.map.mk]
  congr 1
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => simp [alternating, ih]

theorem alternating_pair (u v : List A) (a : A) (b : Bool) :
    FreeGroup.mk (alternating b (u ++ a :: a :: v)) =
      FreeGroup.mk (alternating b (u ++ v)) := by
  induction u generalizing b with
  | nil =>
    cases b <;> exact Quot.sound FreeGroup.Red.Step.cons_not
  | cons x u ih =>
    exact congrArg (fun w => FreeGroup.mk [(x,b)] * w) (ih (!b))

theorem alternating_one {w : List A} (h : Cancels w) (b : Bool) :
    FreeGroup.mk (alternating b w) = 1 := by
  induction h with
  | nil => rfl
  | pair u v a _ ih => exact (alternating_pair u v a b).trans ih

/-- Erasing the signs from a free reduction gives a sequence of pair deletions. -/
theorem erase_one {w : List (A × Bool)} (h : FreeGroup.mk w = 1) :
    Cancels (w.map Prod.fst) := by
  classical
  have hr : FreeGroup.Red w [] := by
    have e : FreeGroup.reduce w = [] := by
      rw [← FreeGroup.toWord_mk, h, FreeGroup.toWord_one]
    exact e ▸ (FreeGroup.reduce.red (L := w))
  clear h
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact .nil
  | head step _ ih =>
    cases step with
    | @not u v a b =>
      simp only [List.map_append, List.map_cons] at ih ⊢
      exact .pair _ _ a ih

theorem cancels_iff (b : Bool) (w : List A) :
    Cancels w ↔ FreeGroup.mk (alternating b w) = 1 :=
  ⟨fun h => alternating_one h b, fun h => by simpa using erase_one h⟩

theorem binary_score (t : E → ZMod 2) (w : List (E × Bool)) :
    score t (FreeGroup.mk w) =
      Multiplicative.ofAdd (((w.map Prod.fst).map t).sum) := by
  have hi : ∀ x : ZMod 2, (Multiplicative.ofAdd x)⁻¹ = Multiplicative.ofAdd x := by decide
  rw [score, FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨x,b⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, hi] <;> rfl

variable (q : (i : Fin 4) → E → Q i) (t : E → ZMod 2)

theorem alternating_exact_iff (b : Bool) (w : List E) :
    exactWord q (FreeGroup.mk (alternating b w)) ↔ ∀ i, Cancels (w.map (q i)) := by
  apply forall_congr'
  intro i
  rw [alternating_map, cancels_iff b]

/-- The positive binary word obstruction. Each projection can be emptied
independently, and the sum of the target bits is one. -/
def Refutation : Prop :=
  ∃ w : List E, (∀ i, Cancels (w.map (q i))) ∧ (w.map t).sum = 1

theorem refutation_iff :
    Refutation q t ↔ ∃ z, exactWord q z ∧ score t z ≠ 1 := by
  have bit : ∀ x : ZMod 2, Multiplicative.ofAdd x ≠ 1 ↔ x = 1 := by decide
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨_, (alternating_exact_iff q true w).mpr hw, ?_⟩
    rw [binary_score, erase_alternating, bit]
    exact h
  · rintro ⟨⟨w⟩, hw, h⟩
    change score t (FreeGroup.mk w) ≠ 1 at h
    rw [binary_score, bit] at h
    refine ⟨w.map Prod.fst, fun i => ?_, h⟩
    have hq : FreeGroup.map (q i) (FreeGroup.mk w) = 1 := hw i
    rw [FreeGroup.map.mk] at hq
    simpa only [List.map_map, Function.comp_def] using erase_one hq

theorem no_refutation_iff :
    ¬ Refutation q t ↔ ∀ z, exactWord q z → score t z = 1 := by
  rw [refutation_iff]
  simp

theorem valid_iff [Fintype E] : Valid q t ↔ ¬ Refutation q t :=
  (obstruction q (score t)).symm.trans (no_refutation_iff q t).symm

theorem lattice_iff [Fintype E] : LatticeTest q t ↔ ¬ Refutation q t :=
  (valid_lattice q t).symm.trans (valid_iff q t)

theorem decide_iff {n : ℕ} {d : Fin 4 → ℕ}
    (a : (i : Fin 4) → Fin n → Fin (d i)) (b : Fin n → ZMod 2) :
    Algorithm.decideGame a b = true ↔ ¬ Refutation a b :=
  (Algorithm.decide_valid a b).trans (valid_iff a b)

#print axioms alternating_exact_iff
#print axioms binary_score
#print axioms refutation_iff
#print axioms no_refutation_iff
#print axioms lattice_iff
#print axioms decide_iff
end Xor4.BinaryBridge

/- The original lemma is printed as an equality. The nontrivial direction is
   Xor4.lemma_two. Normality gives the reverse inclusion uniformly. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

theorem J_le_pair {G : Type} [Group G] {A B C : Subgroup G}
    [A.Normal] [B.Normal] [C.Normal] : J A B C ≤ ⁅A,B⁆ := by
  refine sup_le (sup_le ?_ ?_) (commutator_le_right _ _)
  · exact commutator_mono le_rfl (commutator_le_left _ _)
  · rw [Subgroup.commutator_comm A B]
    exact commutator_mono le_rfl (commutator_le_left _ _)

theorem lemma_two_eq {ι : Type} [Fintype ι] {R S T : Subgroup (FreeGroup ι)}
    [R.Normal] [S.Normal] [T.Normal]
    (hr : Ident R) (hs : Ident S) (ht : Ident T) (join : R ⊔ S ⊔ T = ⊤) :
    ⁅R,S⁆ ⊓ ⁅S,T⁆ ⊓ ⁅R,T⁆ ⊓ lower3 (FreeGroup ι) = J R S T := by
  refine le_antisymm (lemma_two hr hs ht join) (le_inf (le_inf (le_inf J_le_pair ?_) ?_) J_le_lower3)
  · rw [J_rot, J_rot (A := T)]
    exact J_le_pair
  · rw [J_rot, J_swap]
    exact J_le_pair

end Xor4
#print axioms Xor4.lemma_two_eq
