import Xor4.Cells
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Select a full-rank minor of an integer matrix over the rationals. A basis of
the row space gives coordinates separating the lattice. A basis of the
remaining column space then gives the nonzero determinant for Cramer's rule.
The argument also applies when the rank is zero.
-/
namespace Xor4.Quantum.ClassTwo
variable {I J : Type}

/-- Retain independent members of a finite family with the same span. -/
private theorem selectFamily [Fintype I] {V : Type} [AddCommGroup V] [Module ℚ V]
    (w : I → V) :
    ∃ (k : ℕ) (a : Fin k ↪ I),
      Submodule.span ℚ (Set.range (w ∘ a)) = Submodule.span ℚ (Set.range w) ∧
      LinearIndependent ℚ (w ∘ a) := by
  classical
  obtain ⟨K,f,hf,hs,hi⟩ := exists_linearIndependent' ℚ w
  let _ : Fintype K := Fintype.ofInjective f hf
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K,⟨f ∘ e,hf.comp e.injective⟩,?_,hi.comp e e.injective⟩
  exact (congrArg (Submodule.span ℚ) (e.surjective.range_comp (w ∘ f))).trans hs

/-- On the column lattice, vanishing on a spanning family of rows suffices. -/
private theorem rowsDetect {k : ℕ} (v : J → I → ℤ) (rows : Fin k ↪ I)
    (hs : Submodule.span ℚ (Set.range ((fun i j => (v j i : ℚ)) ∘ rows)) =
       Submodule.span ℚ (Set.range (fun i j => (v j i : ℚ))))
    (x : I → ℤ) (hx : x ∈ AddSubgroup.closure (Set.range v))
    (hzero : ∀ a, x (rows a) = 0) : x = 0 := by
  let R : I → J → ℚ := fun i j => v j i
  have hex : ∃ l : (J → ℚ) →ₗ[ℚ] ℚ, ∀ i, l (R i) = x i := by
    refine AddSubgroup.closure_induction (p := fun y _ =>
      ∃ l : (J → ℚ) →ₗ[ℚ] ℚ, ∀ i, l (R i) = y i) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩
      exact ⟨LinearMap.proj j,fun i => rfl⟩
    · exact ⟨0,fun i => by simp⟩
    · rintro _ _ _ _ ⟨l,hl⟩ ⟨m,hm⟩
      exact ⟨l+m,fun i => by simp [hl,hm]⟩
    · rintro _ _ ⟨l,hl⟩
      exact ⟨-l,fun i => by simp [hl]⟩
  obtain ⟨l,hl⟩ := hex
  have hker : Submodule.span ℚ (Set.range (R ∘ rows)) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change l (R (rows a)) = 0
    rw [hl,hzero,Int.cast_zero]
  change Submodule.span ℚ (Set.range (R ∘ rows)) = Submodule.span ℚ (Set.range R) at hs
  rw [hs] at hker
  funext i
  have he : l (R i) = 0 := LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨i,rfl⟩))
  simpa [hl] using he

/-- The selected minor has size equal to the full rational rank. -/
theorem choose_minor_rank [Fintype I] [Fintype J] (v : J → I → ℤ) :
    ∃ (k : ℕ) (rows : Fin k ↪ I) (cols : Fin k ↪ J),
      k = (Matrix.of fun i j => (v j i : ℚ)).rank ∧
      (Matrix.of fun i j => v (cols j) (rows i)).det ≠ 0 ∧
      Clears (AddSubgroup.closure (Set.range v))
        (Matrix.of fun i j => v (cols j) (rows i)).det.natAbs := by
  let R : I → J → ℚ := fun i j => v j i
  obtain ⟨k,rows,hs,hi⟩ := selectFamily R
  let A : Matrix (Fin k) J ℚ := Matrix.of (R ∘ rows)
  have he : A.rank = k := by
    rw [LinearIndependent.rank_matrix (M := A) hi,Fintype.card_fin]
  obtain ⟨m,cols,hs',hi'⟩ := selectFamily A.col
  have hm : m = k := by
    rw [← he,A.rank_eq_finrank_span_cols,← hs',finrank_span_eq_card hi',Fintype.card_fin]
  subst m
  refine ⟨k,rows,cols,?_,?_,?_⟩
  · rw [Matrix.rank_eq_finrank_span_row]
    change k = Module.finrank ℚ (Submodule.span ℚ (Set.range R))
    rw [← hs,finrank_span_eq_card hi,Fintype.card_fin]
  · let B : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => v (cols j) (rows i)
    have hu : IsUnit (B.map (fun z => (z : ℚ))) := Matrix.linearIndependent_col_iff_isUnit.mp hi'
    have hdet : (B.det : ℚ) ≠ 0 := by
      rw [Int.cast_det]
      exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero
    change B.det ≠ 0
    exact fun h => hdet (by rw [h,Int.cast_zero])
  · let f : (I → ℤ) →+ (Fin k → ℤ) :=
      { toFun := fun x a => x (rows a)
        map_zero' := rfl
        map_add' _ _ := rfl }
    apply clears_minor (AddSubgroup.closure (Set.range v)) f (v ∘ cols)
    · exact fun j => AddSubgroup.subset_closure ⟨cols j,rfl⟩
    · intro x hx hzero
      exact rowsDetect v rows hs x hx (congrFun hzero)

/-- An integral minor with nonzero determinant clearing the saturation of
the column lattice, including for a matrix of rank zero. -/
theorem choose_minor [Fintype I] [Fintype J] (v : J → I → ℤ) :
    ∃ (k : ℕ) (rows : Fin k ↪ I) (cols : Fin k ↪ J),
      (Matrix.of fun i j => v (cols j) (rows i)).det ≠ 0 ∧
      Clears (AddSubgroup.closure (Set.range v))
        (Matrix.of fun i j => v (cols j) (rows i)).det.natAbs := by
  obtain ⟨k,rows,cols,_,h⟩ := choose_minor_rank v
  exact ⟨k,rows,cols,h⟩

#print axioms choose_minor
end Xor4.Quantum.ClassTwo
