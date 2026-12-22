import Xor4.Cells
/-! An executable exact integer kernel algorithm. The bit bound in the paper
uses normal forms instead of these rank-one Bézout projections. -/
namespace Xor4.Eliminate
variable {V : Type} [AddCommGroup V]

def lattice (L : List V) : AddSubgroup V := AddSubgroup.closure {x | x ∈ L}

theorem mem_lat {L : List V} {x : V} (hx : x ∈ L) : x ∈ lattice L :=
  AddSubgroup.subset_closure (k := {x | x ∈ L}) hx

theorem lattice_le {L : List V} {P : AddSubgroup V} :
    lattice L ≤ P ↔ ∀ x ∈ L, x ∈ P := AddSubgroup.closure_le P

def pivot (f : V →+ ℤ) : List V → V
  | [] => 0
  | x :: L =>
    let b := pivot f L
    (f x).gcdA (f b) • x + (f x).gcdB (f b) • b

theorem pivot_spec (f : V →+ ℤ) (L : List V) :
    pivot f L ∈ lattice L ∧ ∀ x ∈ L, f (pivot f L) ∣ f x := by
  induction L with
  | nil => simp [pivot]
  | cons x L ih =>
    let b := pivot f L
    have le : lattice L ≤ lattice (x :: L) := lattice_le.mpr
      fun _ h => mem_lat (List.mem_cons_of_mem _ h)
    have h : f (pivot f (x :: L)) = (Int.gcd (f x) (f b) : ℤ) := by
      rw [pivot, Int.gcd_eq_gcd_ab]
      simp only [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,b]
      rw [mul_comm _ (f x),mul_comm _ (f (pivot f L))]
    refine ⟨?_,?_⟩
    · rw [pivot]
      exact (lattice _).add_mem ((lattice _).zsmul_mem (mem_lat List.mem_cons_self) _)
        ((lattice _).zsmul_mem (le ih.1) _)
    · intro y hy
      rw [h]
      rcases List.mem_cons.mp hy with rfl|e
      · exact Int.gcd_dvd_left _ _
      · exact (Int.gcd_dvd_right _ _).trans (ih.2 _ e)

def project (f : V →+ ℤ) (b x : V) := x - (f x / f b) • b
def step (f : V →+ ℤ) (L : List V) := L.map (project f (pivot f L))

theorem step_spec (f : V →+ ℤ) (L : List V) (x : V) :
    x ∈ lattice (step f L) ↔ x ∈ lattice L ∧ f x = 0 := by
  let b := pivot f L
  let K := lattice (step f L)
  have incl : K ≤ lattice L ⊓ f.ker := by
    apply lattice_le.mpr
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    refine ⟨(lattice L).sub_mem (mem_lat ha) ((lattice L).zsmul_mem (pivot_spec f L).1 _),?_⟩
    change f (project f (pivot f L) a) = 0
    rw [project,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,
      Int.ediv_mul_cancel ((pivot_spec f L).2 a ha),sub_self]
  refine ⟨fun h => incl h,?_⟩
  rintro ⟨hx,he⟩
  by_cases e : f b = 0
  · have eq : step f L = L := by
      change L.map (project f b) = L
      have heq : project f b = id := by funext a; simp [project,e]
      rw [heq,List.map_id]
    rwa [eq]
  have aux : ∀ y ∈ lattice L, ∃ z : ℤ, y - z • b ∈ K := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem a ha => exact ⟨f a / f b, mem_lat (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩
    | zero => exact ⟨0,by simp⟩
    | add a c _ _ h g =>
      obtain ⟨z,hz⟩ := h
      obtain ⟨u,hu⟩ := g
      exact ⟨z+u,by rw [add_smul,add_sub_add_comm]; exact K.add_mem hz hu⟩
    | neg a _ h =>
      obtain ⟨z,hz⟩ := h
      exact ⟨-z,by rw [neg_smul]; simpa [sub_eq_add_neg,add_comm] using K.neg_mem hz⟩
  obtain ⟨z,hz⟩ := aux x hx
  have n : f (x - z • b) = 0 := (incl hz).2
  rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,he,zero_sub,neg_eq_zero,mul_eq_zero] at n
  simpa [n.resolve_right e] using hz

def rows : List (V →+ ℤ) → List V → List V
  | [], L => L
  | f :: R, L => rows R (step f L)

theorem rows_spec (R : List (V →+ ℤ)) (L : List V) (x : V) :
    x ∈ lattice (rows R L) ↔ x ∈ lattice L ∧ ∀ f ∈ R, f x = 0 := by
  induction R generalizing L with
  | nil => simp [rows]
  | cons f R h => simp [rows,h,step_spec,and_assoc]

#print axioms rows_spec
end Xor4.Eliminate
