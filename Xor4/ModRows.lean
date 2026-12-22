import Xor4.Eliminate

/-!
One modular equation adds one generator. The positive integer pivot starts
at the modulus, while the group element starts at zero. Keeping the last
multiple of the pivot is essential over a composite modulus.
-/
namespace Xor4.ModRows
open Xor4.Eliminate (lattice lattice_le mem_lat)

variable {m : ℕ} {V : Type} [AddCommGroup V]

/-- Skip the Bézout update when the current gcd already divides this
residue. In particular every update after the gcd reaches 1 is trivial. -/
def update (f : V →+ ZMod m) (p : ℕ × V) (x : V) : ℕ × V :=
  let a := (f x).val
  if p.1 ∣ a then p
  else (a.gcd p.1, a.gcdA p.1 • x + a.gcdB p.1 • p.2)

/-- The first coordinate is the gcd of the modulus and all canonical
residues. The second is a Bézout combination of the input generators. -/
def pivot (f : V →+ ZMod m) (L : List V) : ℕ × V :=
  L.foldl (update f) (m,0)

theorem pivot_append (f : V →+ ZMod m) (L : List V) (x : V) :
    pivot f (L ++ [x]) = update f (pivot f L) x := by simp [pivot]

theorem update_fst (f : V →+ ZMod m) (p : ℕ × V) (x : V) :
    (update f p x).1 = (f x).val.gcd p.1 := by
  by_cases h : p.1 ∣ (f x).val
  · simp [update,h,Nat.gcd_eq_right h]
  · simp [update,h]

theorem pivot_dvd_iff (f : V →+ ZMod m) (L : List V) (b : ℕ) :
    b ∣ (pivot f L).1 ↔ b ∣ m ∧ ∀ x ∈ L, b ∣ (f x).val := by
  induction L using List.reverseRecOn with
  | nil => simp [pivot]
  | append_singleton L x ih =>
    rw [pivot_append,update_fst,Nat.dvd_gcd_iff,ih]
    simp [or_imp,forall_and,and_left_comm,and_comm]

theorem pivot_zero (f : V →+ ZMod m) (L : List V) (h : ∀ x ∈ L, f x = 0) :
    pivot f L = (m,0) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    rw [pivot_append,ih (fun a ha => h a (List.mem_append_left _ ha))]
    simp [update,h x (by simp)]

private theorem bezout (a b : ℕ) :
    ((a.gcd b : ℕ) : ZMod m) =
      a.gcdA b • (a : ZMod m) + a.gcdB b • (b : ZMod m) := by
  rw [← Int.cast_natCast,Nat.gcd_eq_gcd_ab,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_mul,Int.cast_natCast,zsmul_eq_mul,zsmul_eq_mul,
    mul_comm (a : ZMod m),mul_comm (b : ZMod m)]

variable [NeZero m]

theorem pivot_spec (f : V →+ ZMod m) (L : List V) :
    0 < (pivot f L).1 ∧ (pivot f L).1 ∣ m ∧
    (∀ x ∈ L, (pivot f L).1 ∣ (f x).val) ∧
    (pivot f L).2 ∈ lattice L ∧ f (pivot f L).2 = ((pivot f L).1 : ZMod m) := by
  obtain ⟨hd,hv⟩ := (pivot_dvd_iff f L _).mp dvd_rfl
  refine ⟨Nat.pos_of_dvd_of_pos hd (NeZero.pos m),hd,hv,?_⟩
  clear hd hv
  induction L using List.reverseRecOn with
  | nil => simp [pivot]
  | append_singleton L x ih =>
    have le : lattice L ≤ lattice (L ++ [x]) := lattice_le.mpr
      fun _ h => mem_lat (List.mem_append_left _ h)
    rw [pivot_append]
    by_cases h : (pivot f L).1 ∣ (f x).val
    · simpa [update,h] using And.intro (le ih.1) ih.2
    · simp only [update,ite_eq_right h]
      constructor
      · exact (lattice _).add_mem ((lattice _).zsmul_mem (mem_lat (by simp)) _)
          ((lattice _).zsmul_mem (le ih.1) _)
      · rw [map_add,map_zsmul,map_zsmul,ih.2,bezout,ZMod.natCast_zmod_val]

theorem pivot_eq_modulus (f : V →+ ZMod m) (L : List V) :
    (pivot f L).1 = m ↔ ∀ x ∈ L, f x = 0 := by
  constructor
  · intro hm x hx
    have h := (pivot_spec f L).2.2.1 x hx
    rw [hm] at h
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _))
  · intro h
    rw [pivot_zero f L h]

theorem coefficient_bounds (f : V →+ ZMod m) (L : List V) (x : V) :
    (f x).val / (pivot f L).1 < m / (pivot f L).1 ∧ m / (pivot f L).1 ≤ m := by
  obtain ⟨hp,hd,_⟩ := pivot_spec f L
  rw [Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hd]
  exact ⟨ZMod.val_lt _,Nat.div_le_self _ _⟩

/-- A relation on a positive divisor d of m holds modulo m precisely for
integer coefficients divisible by m/d. -/
theorem period_iff {d : ℕ} (hd : d ∣ m) (z : ℤ) :
    z • (d : ZMod m) = 0 ↔ ((m / d : ℕ) : ℤ) ∣ z := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  have e : z • (d : ZMod m) = ((z * (d : ℤ) : ℤ) : ZMod m) := by
    rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne') ?_⟩
    rw [hu,mul_right_comm _ u,← Nat.cast_mul,Nat.div_mul_cancel hd]
  · rintro ⟨u,rfl⟩
    rw [mul_right_comm _ u,← Nat.cast_mul,Nat.div_mul_cancel hd]
    exact dvd_mul_right _ _

def project (f : V →+ ZMod m) (p : ℕ × V) (x : V) : V :=
  x - ((f x).val / p.1) • p.2

def step (f : V →+ ZMod m) (L : List V) : List V :=
  let p := pivot f L
  L.map (project f p) ++ [(m / p.1) • p.2]

theorem step_modulus (f : V →+ ZMod m) (L : List V) (h : (pivot f L).1 = m) :
    step f L = L ++ [0] := by
  have hp := pivot_zero f L ((pivot_eq_modulus f L).mp h)
  have he : project f (m,0) = id := by funext x; simp [project]
  simp [step,hp,he]

omit [NeZero m] in
@[simp] theorem length_step (f : V →+ ZMod m) (L : List V) :
    (step f L).length = L.length + 1 := by simp [step]

theorem step_spec (f : V →+ ZMod m) (L : List V) (x : V) :
    x ∈ lattice (step f L) ↔ x ∈ lattice L ∧ f x = 0 := by
  let p := pivot f L
  let K := lattice (step f L)
  obtain ⟨_,hd,hv,hy,he⟩ := pivot_spec f L
  have incl : K ≤ lattice L ⊓ f.ker := by
    apply lattice_le.mpr
    intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
      refine ⟨(lattice L).sub_mem (mem_lat ha) ((lattice L).nsmul_mem hy _),?_⟩
      change f (project f (pivot f L) a) = 0
      rw [project,map_sub,map_nsmul,he,nsmul_eq_mul,← Nat.cast_mul,
        Nat.div_mul_cancel (hv a ha),ZMod.natCast_zmod_val,sub_self]
    · obtain rfl := List.mem_singleton.mp hh
      refine ⟨(lattice L).nsmul_mem hy _,?_⟩
      change f ((m / (pivot f L).1) • (pivot f L).2) = 0
      rw [map_nsmul,he,nsmul_eq_mul,← Nat.cast_mul,Nat.div_mul_cancel hd,ZMod.natCast_self]
  refine ⟨fun h => incl h,?_⟩
  rintro ⟨hx,hzero⟩
  have aux : ∀ a ∈ lattice L, ∃ z : ℤ, a - z • p.2 ∈ K := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      refine ⟨((f a).val / p.1 : ℕ),?_⟩
      rw [natCast_zsmul]
      exact mem_lat (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    | zero => exact ⟨0,by simp⟩
    | add a c _ _ h g =>
      obtain ⟨z,hz⟩ := h
      obtain ⟨u,hu⟩ := g
      exact ⟨z+u,by rw [add_smul,add_sub_add_comm]; exact K.add_mem hz hu⟩
    | neg a _ h =>
      obtain ⟨z,hz⟩ := h
      exact ⟨-z,by rw [neg_smul]; simpa [sub_eq_add_neg,add_comm] using K.neg_mem hz⟩
  obtain ⟨z,hz⟩ := aux x hx
  have hres : f (x - z • (pivot f L).2) = 0 := (incl hz).2
  rw [map_sub,map_zsmul,he,hzero,zero_sub,neg_eq_zero,period_iff hd] at hres
  obtain ⟨u,hu⟩ := hres
  have hp : (m / p.1) • p.2 ∈ K := mem_lat (List.mem_append_right _ List.mem_cons_self)
  have hz' : z • p.2 ∈ K := by
    rw [hu,mul_comm,mul_smul,natCast_zsmul]
    exact K.zsmul_mem hp u
  simpa using K.add_mem hz hz'

theorem lattice_step (f : V →+ ZMod m) (L : List V) :
    lattice (step f L) = lattice L ⊓ f.ker := by
  ext x
  exact step_spec f L x

def rows : List (V →+ ZMod m) → List V → List V
  | [], L => L
  | f :: R, L => rows R (step f L)

theorem rows_spec (R : List (V →+ ZMod m)) (L : List V) (x : V) :
    x ∈ lattice (rows R L) ↔ x ∈ lattice L ∧ ∀ f ∈ R, f x = 0 := by
  induction R generalizing L with
  | nil => simp [rows]
  | cons f R ih => simp [rows,ih,step_spec,and_assoc]

omit [NeZero m] in
@[simp] theorem length_rows (R : List (V →+ ZMod m)) (L : List V) :
    (rows R L).length = L.length + R.length := by
  induction R generalizing L with
  | nil => simp [rows]
  | cons f R ih => rw [rows,ih,length_step,List.length_cons]; omega

#print axioms rows_spec
#print axioms length_rows
end Xor4.ModRows
