import Xor4.Criterion
import Xor4.Sparse

/-! A base row and at most n labels for each alphabet, even with arbitrarily
many inactive letters. All displayed bounds use n+1 for the number of rows. -/
noncomputable section
namespace Xor4.Point
open Quantum Quantum.ClassTwo

variable {n : ℕ} {S : Type} {Q : Fin 4 → Type} {r : ℕ}
open Classical in
def name (a : Fin (n+1) → S) (x : S) : FreeGroup (Fin n) :=
  if _ : x = a (Fin.last n) then 1
  else if h : ∃ i : Fin n, a i.castSucc = x then FreeGroup.of h.choose else 1

def readBack (a : Fin (n+1) → S) : FreeGroup (Fin n) →* FreeGroup S :=
  FreeGroup.lift fun j => FreeGroup.of (a j.castSucc) * (FreeGroup.of (a (Fin.last n)))⁻¹

theorem name_last (a : Fin (n+1) → S) : name a (a (Fin.last n)) = 1 := by simp [name]

theorem read_name (a : Fin (n+1) → S) (e : Fin (n+1)) :
    readBack a (name a (a e)) = FreeGroup.of (a e) * (FreeGroup.of (a (Fin.last n)))⁻¹ := by
  by_cases h : a e = a (Fin.last n)
  · rw [h,name_last,map_one,mul_inv_cancel]
  have hi : ∃ i : Fin n, a i.castSucc = a e := by
    refine Fin.lastCases (motive := fun j => a j ≠ a (Fin.last n) →
      ∃ i : Fin n, a i.castSucc = a j) ?_ ?_ e h
    · exact fun hz => (hz rfl).elim
    · exact fun i _ => ⟨i,rfl⟩
  simp [name,h,hi,readBack,hi.choose_spec]

def alphabet (q : (i : Fin 4) → Fin (n+1) → Q i) (i : Fin 4) (x : Q i) :=
  enc n (name (q i) x)

def columns (q : (i : Fin 4) → Fin (n+1) → Q i) (e : Fin (n+1)) :
    Columns (fun _ => n) ℤ := fun i => alphabet q i (q i e)

theorem isPoint (q : (i : Fin 4) → Fin (n+1) → Q i) (e : Fin (n+1)) (i : Fin 4) :
    IsPoint (columns q e i) := by
  unfold columns alphabet name
  split
  · exact Or.inl (map_one _)
  · split
    · exact Or.inr ⟨_,enc_of _⟩
    · exact Or.inl (map_one _)

theorem columns_last (q : (i : Fin 4) → Fin (n+1) → Q i) : columns q (Fin.last n) = 1 := by
  funext i
  simp [columns,alphabet,name_last]

def normWord (n : ℕ) : FreeGroup (Fin (n+1)) →* FreeGroup (Fin (n+1)) :=
  FreeGroup.lift fun e => FreeGroup.of e * (FreeGroup.of (Fin.last n))⁻¹

theorem pointed_relations (q : (i : Fin 4) → Fin (n+1) → Q i)
    (t : Fin (n+1) → ZMod r) (ht : Valid q t) :
    (FreeGroup.lift (columns q)).ker ≤
      (FreeGroup.lift (fun e => Multiplicative.ofAdd (t e - t (Fin.last n)))).ker := by
  intro w hw
  have hc : classTwoWord q (normWord n w) := by
    intro i
    let l := FreeGroup.lift fun e => name (q i) (q i e)
    have h₁ : (enc n).comp l =
        (Pi.evalMonoidHom (fun _ : Fin 4 => Cell n ℤ) i).comp (FreeGroup.lift (columns q)) := by
      apply FreeGroup.ext_hom
      intro e
      simp only [MonoidHom.comp_apply,l,FreeGroup.lift_apply_of]
      rfl
    have h₂ : (FreeGroup.map (q i)).comp (normWord n) = (readBack (q i)).comp l := by
      apply FreeGroup.ext_hom
      intro e
      simp [normWord,l,read_name]
    have hm : l w ∈ lower3 (FreeGroup (Fin n)) := by
      apply (cell_faithful _).mp
      change ((enc n).comp l) w = 1
      rw [h₁, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw,map_one]
    exact lower3_map_le (readBack (q i)) ⟨l w,hm,(DFunLike.congr_fun h₂ w).symm⟩
  have e : FreeGroup.lift (fun e => Multiplicative.ofAdd (t e - t (Fin.last n))) =
      (score t).comp (normWord n) := by
    apply FreeGroup.ext_hom
    intro x
    simp only [score,normWord,MonoidHom.comp_apply,FreeGroup.lift_apply_of,map_mul,map_inv]
    rw [sub_eq_add_neg]
    rfl
  rw [e]
  exact ht _ hc
end Xor4.Point
