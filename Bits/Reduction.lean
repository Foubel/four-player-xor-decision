import Xor4

/-!
Two homogeneous systems over the same residue ring for a four-player table.
All tables are indexed by their rows, so unused labels have zero cost.
-/

namespace Bits.Reduction

open Xor4.Eliminate (lattice lattice_le mem_lat)

abbrev Vec (m n : ℕ) := Fin n → ZMod m
abbrev Table (d : Fin 4 → ℕ) (n : ℕ) := (i : Fin 4) → Fin n → Fin (d i)

abbrev Solver (m : ℕ) :=
  {n : ℕ} → List (Vec m n →+ ZMod m) → List (Vec m n) → List (Vec m n)

variable {m n r : ℕ} {d : Fin 4 → ℕ}

def Correct (K : Solver m) : Prop :=
  ∀ {n : ℕ} (R : List (Vec m n →+ ZMod m)) (L : List (Vec m n)) (x : Vec m n),
    x ∈ lattice (K R L) ↔ x ∈ lattice L ∧ ∀ f ∈ R, f x = 0

def row (v : Vec m n) : Vec m n →+ ZMod m where
  toFun x := ∑ e, x e * v e
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

def unit (m : ℕ) (a : Fin n) : Vec m n := fun e => if e = a then 1 else 0

def units (m n : ℕ) : List (Vec m n) := (List.finRange n).map (unit m)

def indicator (m : ℕ) (q : Table d n) (i : Fin 4) (a : Fin n) : Vec m n :=
  fun e => if q i e = q i a then 1 else 0

def firstRows (m : ℕ) (q : Table d n) : List (Vec m n →+ ZMod m) :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange n).map fun a => row (indicator m q i a)

def firstKernel (K : Solver m) (q : Table d n) : List (Vec m n) :=
  K (firstRows m q) (units m n)

/-- The first coordinate stores areas indexed by two input rows. The last
coordinate stores the phase evaluated on the lifted representatives of t. -/
abbrev Col (m n : ℕ) := (Fin 4 → Fin n → Fin n → ZMod m) × ZMod m

def liftCol (q : Table d n) (t : Fin n → ZMod r) (u : Vec m n) : Col m n :=
  ((fun i a b =>
     if q i a < q i b then
       ∑ e, ∑ f, if e < f ∧ q i e = q i a ∧ q i f = q i b then u e * u f else 0
     else 0),
   row (fun e => ((t e).val : ZMod m)) u)

def commCol (m : ℕ) (q : Table d n) (e f : Fin n) : Col m n :=
  ((fun i a b =>
     if q i a < q i b then
       indicator m q i a e * indicator m q i b f -
       indicator m q i a f * indicator m q i b e
     else 0), 0)

def columns (K : Solver m) (q : Table d n) (t : Fin n → ZMod r) : List (Col m n) :=
  (firstKernel K q).map (liftCol q t) ++
  (List.finRange n).flatMap fun e => (List.finRange n).map (commCol m q e)

def secondRows (C : List (Col m n)) : List (Vec m C.length →+ ZMod m) :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange n).flatMap fun a =>
      (List.finRange n).map fun b => row (fun j => (C.get j).1 i a b)

def secondKernel (K : Solver m) (C : List (Col m n)) : List (Vec m C.length) :=
  K (secondRows C) (units m C.length)

def phaseRow (C : List (Col m n)) : Vec m C.length →+ ZMod m :=
  row (fun j => (C.get j).2)

def run (K : Solver m) (q : Table d n) (t : Fin n → ZMod r) : Bool :=
  let C := columns K q t
  (secondKernel K C).all fun x => decide ((phaseRow C x).val % r = 0)

theorem length_units (m n : ℕ) : (units m n).length = n := by simp [units]

private theorem length_flatMap {α β : Type} (L : List α) (f : α → List β)
    (k : ℕ) (h : ∀ a, (f a).length = k) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem length_firstRows (m : ℕ) (q : Table d n) :
    (firstRows m q).length = 4 * n := by
  rw [firstRows, length_flatMap _ _ n (by simp), List.length_finRange]

theorem length_columns (K : Solver m) (q : Table d n) (t : Fin n → ZMod r) :
    (columns K q t).length = (firstKernel K q).length + n * n := by
  rw [columns, List.length_append, List.length_map, length_flatMap _ _ n (by simp),
    List.length_finRange]

theorem length_secondRows (C : List (Col m n)) :
    (secondRows C).length = 4 * (n * n) := by
  rw [secondRows, length_flatMap _ _ (n * n) ?_, List.length_finRange]
  intro i
  rw [length_flatMap _ _ n (by simp), List.length_finRange]

/-! ## Linear combinations over a possibly composite modulus -/

private theorem residue_smul_mem [NeZero m] {V : Type} [AddCommGroup V] [Module (ZMod m) V]
    {P : AddSubgroup V} {v : V} (hv : v ∈ P) (a : ZMod m) : a • v ∈ P := by
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_zmod_val] using P.nsmul_mem hv a.val

theorem mem_units [NeZero m] (x : Vec m n) : x ∈ lattice (units m n) := by
  have he : x = ∑ e, x e • unit m e := by
    funext j
    simp [Finset.sum_apply, unit, smul_eq_mul, mul_ite]
  rw [he]
  exact (lattice _).sum_mem fun e _ =>
    residue_smul_mem (mem_lat (List.mem_map.mpr ⟨e, List.mem_finRange _, rfl⟩)) _

def mix (C : List (Col m n)) : Vec m C.length →+ Col m n where
  toFun x := ∑ j, x j • C.get j
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem mix_unit (C : List (Col m n)) (j : Fin C.length) : mix C (unit m j) = C.get j := by
  simp [mix, unit, ite_smul]

theorem range_mix [NeZero m] (C : List (Col m n)) : (mix C).range = lattice C := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (∑ j, x j • C.get j) ∈ _
    exact (lattice _).sum_mem fun j _ => residue_smul_mem (mem_lat (C.get_mem j)) _
  · apply lattice_le.mpr
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
    exact ⟨unit m j, mix_unit C j⟩

theorem mix_area (C : List (Col m n)) (x : Vec m C.length) (i : Fin 4) (a b : Fin n) :
    (mix C x).1 i a b = row (fun j => (C.get j).1 i a b) x := by
  simp [mix, row, Prod.fst_sum, Finset.sum_apply, smul_eq_mul]

theorem mix_phase (C : List (Col m n)) (x : Vec m C.length) :
    (mix C x).2 = phaseRow C x := by
  simp [mix, phaseRow, row, Prod.snd_sum, smul_eq_mul]

theorem secondKernel_spec [NeZero m] (K : Solver m) (hK : Correct K)
    (C : List (Col m n)) (x : Vec m C.length) :
    x ∈ lattice (secondKernel K C) ↔ (mix C x).1 = 0 := by
  rw [secondKernel, hK, and_iff_right (mem_units x)]
  constructor
  · intro h
    funext i a b
    rw [mix_area]
    exact h _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr
      ⟨a, List.mem_finRange _, List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩⟩⟩)
  · intro h f hf
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hf
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hi
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    rw [← mix_area, h]
    rfl

/-! ## The first system sees every marginal, including the zero rows
corresponding to unused labels. -/

open Xor4 Xor4.Quantum.ClassTwo

def reduced (m : ℕ) (q : Table d n) : Fin n → Columns d (ZMod m) :=
  Modular.reduceTable (Algorithm.letterColumns q) m

def residue (m : ℕ) : Algorithm.Vec n →+ Vec m n where
  toFun x := fun e => (x e : ZMod m)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def reps (u : Vec m n) : Algorithm.Vec n := fun e => ((u e).val : ℤ)

theorem residue_reps [NeZero m] (u : Vec m n) : residue m (reps u) = u := by
  funext e
  simp [residue, reps]

theorem reduced_a (m : ℕ) (q : Table d n) (e : Fin n) (i : Fin 4) (j : Fin (d i)) :
    (reduced m q e i).a j = if q i e = j then 1 else 0 := by
  change ((letter (q i e)).a j : ZMod m) = _
  by_cases h : q i e = j
  · subst j; simp [letter]
  · simp [letter, h, Ne.symm h]

theorem reduced_c (m : ℕ) (q : Table d n) (e : Fin n) (i : Fin 4) (k : Pair (d i)) :
    (reduced m q e i).c k = 0 := by
  change ((letter (q i e)).c k : ZMod m) = _
  simp [letter]

theorem linear_at (m : ℕ) (q : Table d n) (x : Algorithm.Vec n)
    (i : Fin 4) (j : Fin (d i)) :
    Modular.linear (reduced m q) x i j =
      row (fun e => if q i e = j then 1 else 0) (residue m x) := by
  simp [Modular.linear, Finset.sum_apply, Modular.first, zsmul_eq_mul, reduced_a,
    row, residue]

theorem firstKernel_spec [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (x : Algorithm.Vec n) :
    residue m x ∈ lattice (firstKernel K q) ↔ Modular.linear (reduced m q) x = 0 := by
  rw [firstKernel, hK, and_iff_right (mem_units _)]
  constructor
  · intro h
    funext i j
    rw [linear_at]
    by_cases hj : ∃ a, q i a = j
    · obtain ⟨a, rfl⟩ := hj
      exact h (row (indicator m q i a)) (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩⟩)
    · push Not at hj
      simp [row, hj]
  · intro h f hf
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    have e := congrFun (congrFun h i) (q i a)
    rw [linear_at] at e
    exact e

theorem marg_spec [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (w : Algorithm.W n) :
    residue m (counts w) ∈ lattice (firstKernel K q) ↔ Modular.marg (reduced m q) w = 0 := by
  rw [firstKernel_spec K hK, Modular.linear_counts]
  rfl

/-! ## Collection in the fixed order on the rows

For a single letter, a power of any sign contributes no central coordinate.
Thus the quadratic sum uses only strict pairs, even for an even modulus.
-/

theorem power_a (m : ℕ) (q : Table d n) (e : Fin n) (z : ℤ) (i : Fin 4) (j : Fin (d i)) :
    ((reduced m q e ^ z) i).a j = if q i e = j then (z : ZMod m) else 0 := by
  rw [Pi.pow_apply]
  cases z with
  | ofNat a => simp [Cell.a_pow, reduced_a, mul_ite]
  | negSucc a => by_cases h : q i e = j <;> simp [zpow_negSucc, Cell.a_pow, reduced_a, h]

theorem power_c (m : ℕ) (q : Table d n) (e : Fin n) (z : ℤ) (i : Fin 4) (k : Pair (d i)) :
    ((reduced m q e ^ z) i).c k = 0 := by
  have ha : (reduced m q e i).a k.val.1 * (reduced m q e i).a k.val.2 = 0 := by
    by_cases h : q i e = k.val.1
    · have h' : q i e ≠ k.val.2 := fun he => k.property.ne (h.symm.trans he)
      simp [reduced_a, h']
    · simp [reduced_a, h]
  have hp (s : ℕ) : (reduced m q e i ^ s).c k = 0 := by
    induction s with
    | zero => simp
    | succ s ih => simp [pow_succ, ih, Cell.a_pow, reduced_c, mul_assoc, ha]
  rw [Pi.pow_apply]
  cases z with
  | ofNat a => simpa using hp a
  | negSucc a =>
    rw [zpow_negSucc, Cell.c_inv, hp, Cell.a_pow, Cell.a_pow, mul_mul_mul_comm, ha]
    simp

private theorem prod_a (v : Fin n → Columns d (ZMod m)) (L : List (Fin n))
    (hL : L.Pairwise (· < ·)) (i : Fin 4) (j : Fin (d i)) :
    ((L.map v).prod i).a j = ∑ e ∈ L.toFinset, (v e i).a j := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have hn : e ∉ L.toFinset := by simpa using (List.nodup_cons.mp hL.nodup).1
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, Cell.a_mul, ih (List.pairwise_cons.mp hL).2,
      List.toFinset_cons, Finset.sum_insert hn]

private theorem prod_c (v : Fin n → Columns d (ZMod m)) (L : List (Fin n))
    (hL : L.Pairwise (· < ·)) (i : Fin 4) (k : Pair (d i)) (hv : ∀ e, (v e i).c k = 0) :
    ((L.map v).prod i).c k =
      ∑ e ∈ L.toFinset, ∑ f ∈ L.toFinset,
        if e < f then (v e i).a k.val.1 * (v f i).a k.val.2 else 0 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have hn : e ∉ L.toFinset := by simpa using (List.nodup_cons.mp hL.nodup).1
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hL
    have hl' : ∀ f ∈ L.toFinset, e < f := fun f hf => hl f (List.mem_toFinset.mp hf)
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, Cell.c_mul, hv, zero_add, ih ht,
      prod_a v L ht, List.toFinset_cons, Finset.sum_insert hn, add_comm, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_insert hn, ite_eq_right (lt_irrefl e), zero_add]
      exact Finset.sum_congr rfl fun f hf => (ite_eq_left (hl' f hf)).symm
    · refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.sum_insert hn, ite_eq_right (not_lt_of_ge (hl' f hf).le), zero_add]

theorem sorted_area (m : ℕ) (q : Table d n) (x : Algorithm.Vec n) (i : Fin 4) (k : Pair (d i)) :
    (Modular.sortedValue (reduced m q) x i).c k =
      ∑ e, ∑ f, if e < f ∧ q i e = k.val.1 ∧ q i f = k.val.2
        then residue m x e * residue m x f else 0 := by
  rw [Modular.sortedValue, prod_c _ _ (List.pairwise_lt_finRange n) i k
    (fun e => power_c m q e (x e) i k), List.toFinset_finRange]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [power_a, power_a]
  by_cases h : q i e = k.val.1 <;> by_cases h' : q i f = k.val.2 <;> simp [h, h', residue]


/-! ## Recording the area and charge of a word -/

def sample (q : Table d n) : Modular.VC d m →+ (Fin 4 → Fin n → Fin n → ZMod m) where
  toFun c := fun i a b =>
    if h : q i a < q i b then c i ⟨(q i a, q i b), h⟩ else 0
  map_zero' := by funext i a b; split <;> rfl
  map_add' x y := by funext i a b; by_cases h : q i a < q i b <;> simp [h]

def observe (q : Table d n) (t : Fin n → ZMod r) : Modular.Entry d m n →+ Col m n where
  toFun v := (sample q v.1, row (fun e => ((t e).val : ZMod m)) (residue m v.2))
  map_zero' := by simp
  map_add' x y := by simp

theorem observe_lift (m : ℕ) (q : Table d n) (t : Fin n → ZMod r) (x : Algorithm.Vec n) :
    observe q t (Modular.liftData (reduced m q) x) = liftCol q t (residue m x) := by
  apply Prod.ext
  · funext i a b
    simp only [observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Modular.liftData, sample,
      Modular.second, liftCol]
    split
    · exact sorted_area m q x i _
    · rfl
  · rfl

theorem liftCol_zero (m : ℕ) (q : Table d n) (t : Fin n → ZMod r) :
    liftCol q t (0 : Vec m n) = 0 := by
  apply Prod.ext
  · funext i a b
    simp [liftCol]
  · simp [liftCol]

open scoped commutatorElement

private theorem bracket {l : ℕ} (x y : Cell l (ZMod m)) (k : Pair l) :
    (⁅x, y⁆).c k = x.a k.val.1 * y.a k.val.2 - y.a k.val.1 * x.a k.val.2 := by
  simp only [commutatorElement_def, Cell.c_mul, Cell.a_mul, Cell.a_inv, Cell.c_inv]
  ring

theorem observe_comm (m : ℕ) (q : Table d n) (t : Fin n → ZMod r) (e f : Fin n) :
    observe q t (Modular.correction (reduced m q) e f) = commCol m q e f := by
  apply Prod.ext
  · funext i a b
    simp only [observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Modular.correction, sample,
      Modular.second, commCol]
    split
    · rename_i h
      rw [show (⁅reduced m q e, reduced m q f⁆ i) =
         ⁅reduced m q e i, reduced m q f i⁆ from rfl, bracket]
      simp only [reduced_a, indicator]
    · rfl
  · simp [observe, Modular.correction, commCol]

private theorem unused_a (m : ℕ) (q : Table d n) (w : Algorithm.W n) (i : Fin 4)
    (j : Fin (d i)) (h : ∀ e, q i e ≠ j) :
    (FreeGroup.lift (reduced m q) w i).a j = 0 := by
  change Modular.first (FreeGroup.lift (reduced m q) w) i j = 0
  rw [← Modular.linear_counts, linear_at]
  simp [row, h]

private theorem unused_c (m : ℕ) (q : Table d n) (w : Algorithm.W n) (i : Fin 4)
    (k : Pair (d i)) (h : (∀ e, q i e ≠ k.val.1) ∨ (∀ e, q i e ≠ k.val.2)) :
    (FreeGroup.lift (reduced m q) w i).c k = 0 := by
  have hm (x y : Algorithm.W n) :
      (FreeGroup.lift (reduced m q) x i).a k.val.1 *
        (FreeGroup.lift (reduced m q) y i).a k.val.2 = 0 := by
    rcases h with ha | hb
    · rw [unused_a _ _ _ _ _ ha, zero_mul]
    · rw [unused_a _ _ _ _ _ hb, mul_zero]
  induction w using FreeGroup.induction_on with
  | one => simp
  | of e => rw [FreeGroup.lift_apply_of, reduced_c]
  | inv_of e ih => rw [map_inv, Pi.inv_apply, Cell.c_inv, ih, hm]; simp
  | mul x y hx hy => rw [map_mul, Pi.mul_apply, Cell.c_mul, hx, hy, hm]; simp

/-- Only central vectors that come from words are used. Sampling is faithful
on those vectors even when the question maps are far from surjective. -/
theorem sample_zero_iff (m : ℕ) (q : Table d n) (w : Algorithm.W n) :
    sample q (Modular.second (FreeGroup.lift (reduced m q) w)) = 0 ↔
      Modular.second (FreeGroup.lift (reduced m q) w) = 0 := by
  constructor
  · intro h
    funext i k
    rcases k with ⟨⟨j, l⟩, hj⟩
    by_cases ha : ∃ a, q i a = j
    · obtain ⟨a, rfl⟩ := ha
      by_cases hb : ∃ b, q i b = l
      · obtain ⟨b, rfl⟩ := hb
        have he := congrFun (congrFun (congrFun h i) a) b
        simpa [sample, hj] using he
      · push Not at hb
        exact unused_c m q w i _ (Or.inr hb)
    · push Not at ha
      exact unused_c m q w i _ (Or.inl ha)
  · intro h
    rw [h, map_zero]


/-! ## Exactness of the intermediate generating list -/

open Xor4.Algorithm (ordered ordered_counts)

theorem ordered_observe (m : ℕ) (q : Table d n) (t : Fin n → ZMod r) (x : Algorithm.Vec n) :
    observe q t (Modular.pair (reduced m q) (ordered x)) = liftCol q t (residue m x) := by
  rw [Modular.pair, Modular.ordered_value, ordered_counts]
  exact observe_lift m q t x

theorem ordered_marg [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (x : Algorithm.Vec n) :
    Modular.marg (reduced m q) (ordered x) = 0 ↔ residue m x ∈ lattice (firstKernel K q) := by
  rw [← marg_spec K hK, ordered_counts]

theorem columns_realized [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (t : Fin n → ZMod r) :
    lattice (columns K q t) ≤ (Modular.feasible (reduced m q)).map (observe q t) := by
  apply lattice_le.mpr
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    refine ⟨_, ⟨ordered (reps u), ?_, rfl⟩, ?_⟩
    · rw [ordered_marg K hK, residue_reps]
      exact mem_lat hu
    · rw [ordered_observe, residue_reps]
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
    exact ⟨_, ⟨_, Modular.corr_spec (reduced m q) e f⟩, observe_comm m q t e f⟩

/-- All signed counts with the same residues can be represented. In
particular, the ordered word attached to a multiple of m in every coordinate
has both zero observed area and zero observed phase. -/
theorem counts_in_images [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (t : Fin n → ZMod r) (x : Algorithm.Vec n)
    (hx : residue m x ∈ lattice (firstKernel K q)) :
    x ∈ Modular.images (reduced m q) ((lattice (columns K q t)).comap (observe q t)) := by
  let L := lattice (columns K q t)
  let P : AddSubgroup (Modular.Entry d m n) := L.comap (observe q t)
  let I := Modular.images (reduced m q) P
  have aux (y : Algorithm.Vec n) (hy : residue m y ∈ lattice (firstKernel K q))
      (ho : liftCol q t (residue m y) ∈ L) : y ∈ I := by
    refine ⟨ordered y, ⟨(ordered_marg K hK q y).mpr hy, ?_⟩, ordered_counts y⟩
    change observe q t (Modular.pair (reduced m q) (ordered y)) ∈ L
    rw [ordered_observe]
    exact ho
  have incl : lattice (firstKernel K q) ≤ I.map (residue m) := by
    apply lattice_le.mpr
    intro u hu
    refine ⟨reps u, aux _ ?_ ?_, residue_reps u⟩
    · rw [residue_reps]
      exact mem_lat hu
    · rw [residue_reps]
      exact mem_lat (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
  obtain ⟨y, hy, he⟩ := incl hx
  have hzero : residue m (x - y) = 0 := by rw [map_sub, he, sub_self]
  have hdiff : x - y ∈ I := by
    apply aux
    · rw [hzero]
      exact (lattice _).zero_mem
    · rw [hzero, liftCol_zero]
      exact L.zero_mem
  simpa only [sub_add_cancel] using I.add_mem hdiff hy

theorem word_in_columns [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (t : Fin n → ZMod r) (w : Algorithm.W n)
    (hw : Modular.marg (reduced m q) w = 0) :
    observe q t (Modular.pair (reduced m q) w) ∈ lattice (columns K q t) := by
  let g := reduced m q
  let P : AddSubgroup (Modular.Entry d m n) := (lattice (columns K q t)).comap (observe q t)
  have hc : ∀ e f, basic e f ∈ Modular.pulled g P := by
    intro e f
    obtain ⟨h, he⟩ := Modular.corr_spec g e f
    refine ⟨h, ?_⟩
    rw [he]
    change observe q t (Modular.correction (reduced m q) e f) ∈ lattice (columns K q t)
    rw [observe_comm]
    exact mem_lat (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e, List.mem_finRange _, List.mem_map.mpr ⟨f, List.mem_finRange _, rfl⟩⟩))
  obtain ⟨y, hy, he⟩ := counts_in_images K hK q t _ ((marg_spec K hK q w).mpr hw)
  have hd : counts (w * y⁻¹) = 0 := by rw [counts_mul, counts_inv, he, add_neg_cancel]
  have h : w ∈ Modular.pulled g P := by
    simpa using (Modular.pulled g P).mul_mem (normal_contains _ hc hd) hy
  exact h.2

theorem columns_spec [NeZero m] (K : Solver m) (hK : Correct K)
    (q : Table d n) (t : Fin n → ZMod r) :
    lattice (columns K q t) = (Modular.feasible (reduced m q)).map (observe q t) := by
  apply le_antisymm (columns_realized K hK q t)
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact word_in_columns K hK q t w hw


/-! ## The phase test and the reference decision -/

theorem cast_zero_iff [NeZero m] (hr : r ∣ m) (a : ZMod m) :
    a.val % r = 0 ↔ ZMod.castHom hr (ZMod r) a = 0 := by
  have he : ZMod.castHom hr (ZMod r) a = (a.val : ZMod r) := by
    simpa only [ZMod.natCast_zmod_val] using map_natCast (ZMod.castHom hr (ZMod r)) a.val
  rw [he, ← ZMod.val_eq_zero, ZMod.val_natCast]

theorem observe_score [NeZero r] (hr : r ∣ m) (q : Table d n)
    (t : Fin n → ZMod r) (w : Algorithm.W n) :
    ZMod.castHom hr (ZMod r) (observe q t (Modular.pair (reduced m q) w)).2 = 0 ↔
      score t w = 1 := by
  rw [← Modular.test_score (d := d) m t w]
  change ZMod.castHom hr (ZMod r) (∑ e, (counts w e : ZMod m) * ((t e).val : ZMod m)) = 0 ↔
    (∑ e, counts w e • t e) = 0
  simp only [map_sum, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val, zsmul_eq_mul]

theorem run_all_iff [NeZero m] (K : Solver m) (hK : Correct K) (hr : r ∣ m)
    (q : Table d n) (t : Fin n → ZMod r) :
    run K q t = true ↔ ∀ z ∈ lattice (columns K q t), z.1 = 0 →
      ZMod.castHom hr (ZMod r) z.2 = 0 := by
  let C := columns K q t
  let χ := (ZMod.castHom hr (ZMod r)).toAddMonoidHom.comp (phaseRow C)
  have he : run K q t = true ↔ lattice (secondKernel K C) ≤ χ.ker := by
    change (secondKernel K C).all (fun x => decide ((phaseRow C x).val % r = 0)) = true ↔ _
    rw [List.all_eq_true, lattice_le]
    simp only [decide_eq_true_eq, cast_zero_iff hr, AddMonoidHom.mem_ker]
    rfl
  rw [he, ← range_mix]
  constructor
  · rintro h _ ⟨x, rfl⟩ hx
    rw [mix_phase]
    exact h ((secondKernel_spec K hK C x).mpr hx)
  · intro h x hx
    have hzero := (secondKernel_spec K hK C x).mp hx
    have hy := h (mix C x) ⟨x, rfl⟩ hzero
    rw [mix_phase] at hy
    exact hy

/-- Two modular kernels suffice. The reference algorithm in the conclusion
keeps integral signed counts throughout. No primality or parity restriction
on either modulus is needed. -/
theorem run_eq [NeZero m] [NeZero r] (K : Solver m) (hK : Correct K) (hr : r ∣ m)
    (q : Table d n) (t : Fin n → ZMod r) :
    run K q t = Modular.accepts (Modular.reduceTable (Algorithm.letterColumns q) m) t := by
  apply Bool.eq_iff_iff.mpr
  rw [run_all_iff K hK hr, columns_spec K hK, Modular.accepts_iff]
  constructor
  · intro h w hw
    have hg : FreeGroup.lift (reduced m q) w = 1 := hw
    have hm : Modular.marg (reduced m q) w = 0 := by rw [Modular.marg, hg]; rfl
    apply (observe_score hr q t w).mp
    apply h _ ⟨_, ⟨w, hm, rfl⟩, rfl⟩
    exact (sample_zero_iff m q w).mpr (by rw [hg]; rfl)
  · rintro h _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hz
    apply (observe_score hr q t w).mpr
    exact h w (Modular.columns_ext hw ((sample_zero_iff m q w).mp hz))

#print axioms columns_spec
#print axioms run_eq

end Bits.Reduction
