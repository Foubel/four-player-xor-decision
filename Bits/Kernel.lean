import Xor4

/-!
A modular kernel using a fixed number of Euclidean steps per input vector.
The two natural numbers are exact remainders. The two vectors live directly
in the input group, so no growing integer Bézout coefficients are stored.
-/

namespace Bits.Kernel
open Xor4.Eliminate (lattice lattice_le mem_lat)

variable {m b : ℕ} {V : Type} [AddCommGroup V]

/-- The state consists of two remainders and two matching vectors. -/
abbrev State (V : Type) := ℕ × ℕ × V × V

/-- After termination the state is fixed, including both vectors. -/
def tick (s : State V) : State V :=
  let (d,a,y,x) := s
  if a = 0 then s else (a,d % a,x,y - (d / a) • x)

/-- Combine the current pivot with one new generator. -/
def update (b : ℕ) (f : V →+ ZMod m) (p : ℕ × V) (x : V) : ℕ × V :=
  let s := (tick^[2*b+2]) (p.1,(f x).val,p.2,x)
  (s.1,s.2.2.1)

def pivot (b : ℕ) (f : V →+ ZMod m) (L : List V) : ℕ × V :=
  L.foldl (update b f) (m,0)

def project (f : V →+ ZMod m) (p : ℕ × V) (x : V) : V :=
  x - ((f x).val / p.1) • p.2

/-- Append the period multiple even when it happens to be zero. -/
def step (b : ℕ) (f : V →+ ZMod m) (L : List V) : List V :=
  let p := pivot b f L
  L.map (project f p) ++ [(m / p.1) • p.2]

def rows (b : ℕ) (R : List (V →+ ZMod m)) (L : List V) : List V :=
  R.foldl (fun L f => step b f L) L

@[simp] theorem length_step (b : ℕ) (f : V →+ ZMod m) (L : List V) :
    (step b f L).length = L.length + 1 := by simp [step]

@[simp] theorem length_rows (b : ℕ) (R : List (V →+ ZMod m)) (L : List V) :
    (rows b R L).length = L.length + R.length := by
  induction R generalizing L with
  | nil => simp [rows]
  | cons f R ih =>
    change (rows b R (step b f L)).length = _
    rw [ih,length_step,List.length_cons]
    omega

/-! ### Euclidean arithmetic -/

theorem tick_fixed (s : State V) (ha : s.2.1 = 0) : tick s = s := by
  rcases s with ⟨d,a,y,x⟩
  change a = 0 at ha
  simp [tick,ha]

/-- Every remainder stays within the initial upper bound. -/
theorem tick_bounds (s : State V) (hd : s.1 ≤ m) (ha : s.2.1 ≤ m) :
    (tick s).1 ≤ m ∧ (tick s).2.1 ≤ m := by
  rcases s with ⟨d,a,y,x⟩
  by_cases h : a = 0
  · rw [tick_fixed _ h]
    exact ⟨hd,ha⟩
  simp only [tick, ite_eq_right h]
  exact ⟨ha,(Nat.mod_le d a).trans hd⟩

theorem iterate_bounds (n : ℕ) (s : State V) (hd : s.1 ≤ m) (ha : s.2.1 ≤ m) :
    (tick^[n] s).1 ≤ m ∧ (tick^[n] s).2.1 ≤ m := by
  induction n with
  | zero => exact ⟨hd,ha⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tick_bounds _ ih.1 ih.2

/-- If the intermediate remainder is r ≠ 0, the next is at most
both r and a-r. This does not require the initial pair to be sorted. -/
theorem tick_halves (s : State V) : 2 * (tick (tick s)).2.1 ≤ s.2.1 := by
  rcases s with ⟨d,a,y,x⟩
  by_cases ha : a = 0
  · simp [tick,ha]
  by_cases hr : d % a = 0
  · simp [tick,ha,hr]
  simp only [tick,ite_eq_right ha,ite_eq_right hr]
  have h₁ := Nat.mod_lt a (Nat.pos_of_ne_zero hr)
  have h₂ : a % (d % a) ≤ a - (d % a) := by
    rw [Nat.mod_eq_sub_mod (Nat.mod_lt d (Nat.pos_of_ne_zero ha)).le]
    exact Nat.mod_le _ _
  omega

theorem iterate_zero (s : State V) (ha : s.2.1 < 2 ^ b) :
    (tick^[2*b+2] s).2.1 = 0 := by
  induction b generalizing s with
  | zero =>
    rw [pow_zero] at ha
    have hz : s.2.1 = 0 := by omega
    rw [Function.iterate_fixed (tick_fixed s hz)]
    exact hz
  | succ b ih =>
    rw [show 2*b.succ+2 = (2*b+2)+2 by omega, Function.iterate_add_apply]
    apply ih
    change (tick (tick s)).2.1 < 2 ^ b
    rw [Nat.pow_succ] at ha
    have := tick_halves s
    omega

theorem tick_gcd (s : State V) :
    (tick s).2.1.gcd (tick s).1 = s.2.1.gcd s.1 := by
  rcases s with ⟨d,a,y,x⟩
  by_cases ha : a = 0
  · simp [tick,ha]
  simp only [tick,ite_eq_right ha]
  exact (Nat.gcd_rec a d).symm

theorem iterate_gcd (n : ℕ) (s : State V) :
    (tick^[n] s).2.1.gcd (tick^[n] s).1 = s.2.1.gcd s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',tick_gcd,ih]

theorem pivot_append (b : ℕ) (f : V →+ ZMod m) (L : List V) (x : V) :
    pivot b f (L ++ [x]) = update b f (pivot b f L) x := by simp [pivot]

variable [NeZero m]

theorem update_fst (hm : m < 2 ^ b) (f : V →+ ZMod m) (p : ℕ × V) (x : V) :
    (update b f p x).1 = (f x).val.gcd p.1 := by
  let s : State V := (p.1,(f x).val,p.2,x)
  have ha : s.2.1 < 2 ^ b := lt_trans (ZMod.val_lt _) hm
  have h := iterate_gcd (2*b+2) s
  rw [iterate_zero s ha,Nat.gcd_zero_left] at h
  exact h

theorem pivot_dvd_iff (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) (k : ℕ) :
    k ∣ (pivot b f L).1 ↔ k ∣ m ∧ ∀ x ∈ L, k ∣ (f x).val := by
  induction L using List.reverseRecOn with
  | nil => simp [pivot]
  | append_singleton L x ih =>
    rw [pivot_append,update_fst hm,Nat.dvd_gcd_iff,ih]
    simp [or_imp,forall_and,and_left_comm,and_comm]

/-! ### Vector invariants -/

/-- The remainders give the images of their vectors after casting. In
particular, the initial remainder m has image zero, without truncating m. -/
def Matched (K : AddSubgroup V) (f : V →+ ZMod m) (s : State V) : Prop :=
  (s.2.2.1 ∈ K ∧ f s.2.2.1 = (s.1 : ZMod m)) ∧
  (s.2.2.2 ∈ K ∧ f s.2.2.2 = (s.2.1 : ZMod m))

omit [NeZero m] in
theorem tick_matched {K : AddSubgroup V} {f : V →+ ZMod m} {s : State V}
    (h : Matched K f s) : Matched K f (tick s) := by
  rcases s with ⟨d,a,y,x⟩
  by_cases ha : a = 0
  · rw [tick_fixed _ ha]
    exact h
  simp only [Matched,tick,ite_eq_right ha] at h ⊢
  refine ⟨h.2,K.sub_mem h.1.1 (K.nsmul_mem h.2.1 _),?_⟩
  rw [map_sub,map_nsmul,h.1.2,h.2.2,nsmul_eq_mul,← Nat.cast_mul,
      ← Nat.cast_sub (Nat.div_mul_le_self d a),Nat.mod_eq_sub_div_mul]

omit [NeZero m] in
theorem iterate_matched {K : AddSubgroup V} {f : V →+ ZMod m} {s : State V}
    (n : ℕ) (h : Matched K f s) : Matched K f (tick^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tick_matched ih

theorem pivot_mem_val (b : ℕ) (f : V →+ ZMod m) (L : List V) :
    (pivot b f L).2 ∈ lattice L ∧ f (pivot b f L).2 = ((pivot b f L).1 : ZMod m) := by
  induction L using List.reverseRecOn with
  | nil => simp [pivot]
  | append_singleton L x ih =>
    have le : lattice L ≤ lattice (L ++ [x]) := lattice_le.mpr
      fun _ h => mem_lat (List.mem_append_left _ h)
    let p := pivot b f L
    have h : Matched (lattice (L ++ [x])) f (p.1,(f x).val,p.2,x) :=
      ⟨⟨le ih.1,ih.2⟩,mem_lat (by simp),(ZMod.natCast_zmod_val _).symm⟩
    rw [pivot_append]
    exact (iterate_matched (2*b+2) h).1

theorem pivot_spec (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) :
    0 < (pivot b f L).1 ∧ (pivot b f L).1 ∣ m ∧
    (∀ x ∈ L, (pivot b f L).1 ∣ (f x).val) ∧
    (pivot b f L).2 ∈ lattice L ∧ f (pivot b f L).2 = ((pivot b f L).1 : ZMod m) := by
  obtain ⟨hd,hv⟩ := (pivot_dvd_iff hm f L _).mp dvd_rfl
  exact ⟨Nat.pos_of_dvd_of_pos hd (NeZero.pos m),hd,hv,pivot_mem_val b f L⟩

theorem pivot_bounds (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) :
    0 < (pivot b f L).1 ∧ (pivot b f L).1 ≤ m := by
  obtain ⟨hp,hd,_⟩ := pivot_spec hm f L
  exact ⟨hp,Nat.le_of_dvd (NeZero.pos m) hd⟩

theorem coefficient_bounds (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) (x : V) :
    (f x).val / (pivot b f L).1 < m / (pivot b f L).1 ∧
    m / (pivot b f L).1 ≤ m := by
  obtain ⟨hp,hd,_⟩ := pivot_spec hm f L
  rw [Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hd]
  exact ⟨ZMod.val_lt _,Nat.div_le_self _ _⟩

/-! ### Kernel and list of equations -/

omit [NeZero m] in
/-- Each generator is its projection plus a multiple of the pivot.
This decomposition uses the subgroup sum, so it remains valid on taking
negative coefficients and does not assume that projection is additive. -/
theorem step_span (b : ℕ) (f : V →+ ZMod m) (L : List V) :
    lattice L ≤ lattice (step b f L) ⊔ AddSubgroup.zmultiples (pivot b f L).2 := by
  let p := pivot b f L
  apply lattice_le.mpr
  intro x hx
  refine AddSubgroup.mem_sup.mpr ⟨project f p x,?_,((f x).val / p.1) • p.2,?_,sub_add_cancel _ _⟩
  · exact mem_lat (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
  · exact (AddSubgroup.zmultiples p.2).nsmul_mem (AddSubgroup.mem_zmultiples _) _

theorem step_le (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) :
    lattice (step b f L) ≤ lattice L ⊓ f.ker := by
  obtain ⟨_,hd,hv,hy,he⟩ := pivot_spec hm f L
  apply lattice_le.mpr
  intro w hw
  rcases List.mem_append.mp hw with hh | hh
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    refine ⟨(lattice L).sub_mem (mem_lat ha) ((lattice L).nsmul_mem hy _),?_⟩
    change f (project f (pivot b f L) a) = 0
    rw [project,map_sub,map_nsmul,he,nsmul_eq_mul,← Nat.cast_mul,
      Nat.div_mul_cancel (hv a ha),ZMod.natCast_zmod_val,sub_self]
  · obtain rfl := List.mem_singleton.mp hh
    refine ⟨(lattice L).nsmul_mem hy _,?_⟩
    change f ((m / (pivot b f L).1) • (pivot b f L).2) = 0
    rw [map_nsmul,he,nsmul_eq_mul,← Nat.cast_mul,Nat.div_mul_cancel hd,ZMod.natCast_self]

/-- The order of the pivot image is m/d. A multiple of the pivot in
the kernel is therefore an integer multiple of the final generator. -/
theorem step_spec (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) (x : V) :
    x ∈ lattice (step b f L) ↔ x ∈ lattice L ∧ f x = 0 := by
  let p := pivot b f L
  let K := lattice (step b f L)
  have incl := step_le hm f L
  refine ⟨fun h => incl h,?_⟩
  rintro ⟨hx,hzero⟩
  obtain ⟨w,hw,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp (step_span b f L hx)
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  obtain ⟨_,hd,_,_,he⟩ := pivot_spec hm f L
  have hw0 : f w = 0 := (incl hw).2
  rw [map_add,hw0,zero_add,map_zsmul,he,Xor4.ModRows.period_iff hd] at hzero
  obtain ⟨u,hu⟩ := hzero
  have hp : (m / p.1) • p.2 ∈ K := mem_lat (List.mem_append_right _ List.mem_cons_self)
  apply K.add_mem hw
  rw [hu,mul_comm,mul_smul,natCast_zsmul]
  exact K.zsmul_mem hp u

theorem lattice_step (hm : m < 2 ^ b) (f : V →+ ZMod m) (L : List V) :
    lattice (step b f L) = lattice L ⊓ f.ker := by
  ext x
  exact step_spec hm f L x

theorem rows_spec (hm : m < 2 ^ b) (R : List (V →+ ZMod m)) (L : List V) (x : V) :
    x ∈ lattice (rows b R L) ↔ x ∈ lattice L ∧ ∀ f ∈ R, f x = 0 := by
  induction R generalizing L with
  | nil => simp [rows]
  | cons f R ih =>
    change x ∈ lattice (rows b R (step b f L)) ↔ _
    rw [ih,step_spec hm]
    simp [and_assoc]

#print axioms rows_spec
#print axioms length_rows
end Bits.Kernel
