import Xor4.Main
import Xor4.Area

/-! No assumption that the first-order kernel is primitive at degree two. -/
noncomputable section
namespace Xor4
open Quantum.ClassTwo
open scoped commutatorElement

variable {E : Type} {d : Fin 4 → ℕ} (g : E → Columns d ℤ)

/-- Commutator corrections can always be made with zero signed counts. -/
theorem realize_area {c : C d} (hc : c ∈ commutatorImage g) :
    ∃ w : FreeGroup E, counts w = 0 ∧ first (FreeGroup.lift g w) = 0 ∧
      second (FreeGroup.lift g w) = c := by
  let L := (exponents E).ker.map (FreeGroup.lift g)
  have incl : commutatorImage g ≤ centralImage L := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨e,f,rfl⟩
    have h : ⁅g e, g f⁆ ∈ L := by
      refine ⟨⁅FreeGroup.of e,FreeGroup.of f⁆,?_,?_⟩
      · apply MonoidHom.mem_ker.mpr
        rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _
      · simp only [map_commutatorElement,FreeGroup.lift_apply_of]
    refine ⟨⟨_,h⟩, ?_, rfl⟩
    funext i
    exact cell_bracket_a (g e i) (g f i)
  obtain ⟨⟨_,w,hw,rfl⟩,hf,hs⟩ := incl hc
  exact ⟨w,congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hw),hf,hs⟩

theorem twice_word (hg : ∀ e i, Cell.Simple (g e i)) (w : FreeGroup E)
    (hw : first (FreeGroup.lift g w) = 0) :
    ∃ z, FreeGroup.lift g z = 1 ∧ counts z = (2:ℕ) • counts w := by
  let x := FreeGroup.lift g w
  have hc : second x ∈ centralImage (FreeGroup.lift g).range :=
    ⟨⟨x, w, rfl⟩, hw, rfl⟩
  obtain ⟨v,hv,ha,hb⟩ := realize_area g (twice_central_mem g hg hc)
  have he : x ^ 2 = FreeGroup.lift g v := by
    apply columns_ext
    · rw [first_pow,ha,show first x = 0 from hw,smul_zero]
    · rw [second_central_pow hw,hb]
  exact ⟨w^2*v⁻¹,by rw [map_mul,map_pow,map_inv,show FreeGroup.lift g w ^ 2 = _ from he,
                         mul_inv_cancel],by simp [pow_two,hv,two_smul]⟩

variable [Fintype E] {Q : Fin 4 → Type} [∀ i, Fintype (Q i)]
variable (q : (i : Fin 4) → E → Q i)

def marginLattice : Set (E → ℤ) :=
  {u | ∃ w, first (FreeGroup.lift (table q) w) = 0 ∧ counts w = u}

theorem margin_sandwich :
    latticeExact q ⊆ marginLattice q ∧
    ∀ u ∈ marginLattice q, (2:ℕ) • u ∈ latticeExact q := by
  rw [four_lattices]
  constructor
  · rintro _ ⟨w,h,rfl⟩
    refine ⟨w, ?_, rfl⟩
    rw [MonoidHom.mem_ker.mp ((table_ker q w).mpr h)]
    rfl
  · rintro _ ⟨w,h,rfl⟩
    obtain ⟨z,hz,he⟩ := twice_word (table q) (fun _ _ => Cell.simple_letter _) w h
    exact ⟨z,(table_ker q z).mp hz,he⟩

#print axioms margin_sandwich

/-- Odd moduli need only the ordinary margins. This is cancellation
in the target and does not saturate the integer obstruction lattice. -/
theorem odd_margin {r : ℕ} (hr : Odd r) (t : E → ZMod r) :
    LatticeTest q t ↔ ∀ u ∈ marginLattice q, ∑ e, u e • t e = 0 := by
  obtain ⟨le,h₂⟩ := margin_sandwich q
  rw [four_lattices q] at le h₂
  refine ⟨fun h u hu => ?_,fun h u hu => h u (le hu)⟩
  let z := ∑ e, u e • t e
  have he : z + z = 0 := by
    have hh := h _ (h₂ _ hu)
    simp only [two_smul,Pi.add_apply,add_smul, Finset.sum_add_distrib] at hh
    exact hh
  have hz : r • z = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨k,hk⟩ := hr
  have hd : (2*k+1) • z = 0 := (congrArg (fun l : ℕ => l • z) hk.symm).trans hz
  rw [add_smul,one_smul,mul_comm 2,mul_smul,two_smul,he,smul_zero,zero_add] at hd
  exact hd

#print axioms odd_margin
end Xor4
