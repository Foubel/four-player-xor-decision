import Bits.Parse

/-!
Recognition of precisely the image of the binary table format. A valid input
may pad any field with leading zeroes, including a redundant common padding.
No dimensions or table are needed to run the checker.
-/

namespace Bits.CheckInput
open Wire

abbrev Tape := List Bool

def width (l : Tape) := Wire.width l.length

/-- Length of the unary prefix before the first zero. -/
def k (l : Tape) := (l.foldl countStep (0, true)).1

/-- The inferred row count is defined even for malformed inputs. -/
def n (l : Tape) := ((l.length - (k l + 1)) / k l - 1) / 5

def size (l : Tape) := k l + 1 + (5 * n l + 1) * k l

def bitsAt (l : Tape) (u : ℕ) :=
  List.ofFn fun j : Fin (k l) => (l[(k l + 1) + (u * k l + j.val)]?).getD false

def value (l : Tape) (u : ℕ) := decode (bitsAt l u)

def valid (l : Tape) : Prop :=
  0 < k l ∧ 0 < n l ∧ l.length = size l ∧
  ∀ e : Fin (n l), value l (5 * e.val + 4 + 1) < value l 0

instance (l : Tape) : Decidable (valid l) := by unfold valid; infer_instance

theorem k_le (l : Tape) : k l ≤ l.length := counted l

theorem n_le (l : Tape) : n l ≤ l.length := by
  unfold n
  exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))

theorem value_lt (l : Tape) (u : ℕ) : value l u < 2 ^ k l := by
  simpa only [value, bitsAt, List.length_ofFn] using decode_lt (bitsAt l u)

theorem put_decode (l : Tape) : put l.length (decode l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have hd : decode (l ++ [y]) = feed (decode l) y := by simp [decode]
    rw [List.length_append, List.length_singleton, hd, put]
    have h₁ : feed (decode l) y / 2 = decode l := by cases y <;> simp [feed] <;> omega
    have h₂ : decide (feed (decode l) y % 2 = 1) = y := by
      cases y with
      | false => apply decide_eq_false_iff_not.mpr; change ¬ (decode l + decode l + 0) % 2 = 1; omega
      | true => apply decide_eq_true_iff.mpr; change (decode l + decode l + 1) % 2 = 1; omega
    rw [h₁, h₂, ih]

theorem put_value (l : Tape) (u : ℕ) : put (k l) (value l u) = bitsAt l u := by
  simpa only [value, bitsAt, List.length_ofFn] using put_decode (bitsAt l u)

private theorem header_cases (l : Tape) :
    (∃ h, l = List.replicate h true) ∨ ∃ h v, l = header h ++ v := by
  induction l with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons x l ih =>
    cases x with
    | false => exact Or.inr ⟨0, l, rfl⟩
    | true =>
      rcases ih with ⟨h, rfl⟩ | ⟨h, v, rfl⟩
      · exact Or.inl ⟨h+1, by rw [List.replicate_succ]⟩
      · exact Or.inr ⟨h+1, v, by simp [header, List.replicate_succ]⟩

private theorem k_replicate (h : ℕ) : k (List.replicate h true) = h := by
  suffices hh : (List.replicate h true).foldl countStep (0, true) = (h, true) by
    rw [k, hh]
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    rfl

theorem has_header (l : Tape) (hl : k l < l.length) : ∃ v, l = header (k l) ++ v := by
  rcases header_cases l with ⟨h, rfl⟩ | ⟨h, v, rfl⟩
  · rw [k_replicate, List.length_replicate] at hl
    exact (lt_irrefl _ hl).elim
  · refine ⟨v, ?_⟩
    rw [k, counted_header]

theorem frame_value (l : Tape) (fs : List ℕ)
    (hk : 0 < k l) (hl : l.length = k l + 1 + fs.length * k l)
    (hf : ∀ u, ∀ hu : u < fs.length, fs[u] = value l u) :
    frame (k l) fs = l := by
  have he : (frame (k l) fs).length = l.length := (frame_length _ _).trans hl.symm
  obtain ⟨v, hv⟩ := has_header l (by omega)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · by_cases hh : i < k l + 1
    · have hp : i < (header (k l)).length := by simpa [header] using hh
      rw [frame, List.getElem?_append_left hp]
      exact (List.getElem?_append_left (l₂ := v) hp).symm.trans (congrArg (·[i]?) hv.symm)
    · let u := (i - (k l + 1)) / k l
      let j := (i - (k l + 1)) % k l
      have hu : u < fs.length := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
      have hj : j < k l := Nat.mod_lt _ hk
      have hij : k l + 1 + (u * k l + j) = i := by
        unfold u j
        rw [Nat.div_add_mod']
        omega
      have ha := frame_at (k l) u j fs hu hj
      rw [hij, hf u hu, put_value, bitsAt, List.getElem?_ofFn, dite_eq_left hj] at ha
      simpa only [hij, List.getElem?_eq_getElem hi, Option.getD_some] using ha
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]


theorem value_read (l : Tape) (u : ℕ) :
    value l u = Wire.read l (k l + 1 + u * k l) (k l) := by
  simp [value, Wire.read, bitsAt, takeBits, Nat.add_assoc]

theorem k_wire (s : Game) : k s.wire = s.k := by rw [k, Game.wire, frame, counted_header]

theorem n_wire (s : Game) : n s.wire = s.n := by
  have hs : s.wire.length = s.k + 1 + (5 * s.n + 1) * s.k := s.size_formula
  rw [n, k_wire, hs, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ s.kpos,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]

theorem value_wire (s : Game) (u : ℕ) (hu : u < 5 * s.n + 1) :
    value s.wire u = s.field u := by
  have hf : u < s.fields.length := by simpa [Game.fields] using hu
  have hg : s.fields[u] = s.field u := by simp only [Game.fields, List.getElem_ofFn]
  rw [value_read, k_wire, Game.wire, read_field _ _ _ hf (by rw [hg]; exact s.field_lt u), hg]

theorem valid_wire (s : Game) : valid s.wire := by
  refine ⟨by rw [k_wire]; exact s.kpos, by rw [n_wire]; exact s.hn, ?_, ?_⟩
  · rw [size, k_wire, n_wire]
    exact s.size_formula
  · rw [n_wire]
    intro e
    rw [value_wire s _ (by omega), value_wire s _ (by omega), s.field_t]
    have hz : s.field 0 = s.r := by simp [Game.field]
    rw [hz]
    exact ZMod.val_lt _

def build (l : Tape) (h : valid l) : Game where
  n := n l
  d _ := 2 ^ k l
  r := value l 0
  k := k l
  q i e := ⟨value l (5 * e.val + i.val + 1), value_lt l _⟩
  t e := (value l (5 * e.val + 4 + 1) : ZMod (value l 0))
  hn := h.2.1
  hr := lt_of_le_of_lt (Nat.zero_le _) (h.2.2.2 ⟨0, h.2.1⟩)
  hrk := value_lt l _
  hq _ _ := value_lt l _

theorem build_field (l : Tape) (h : valid l) (u : ℕ) (hu : u < 5 * n l + 1) :
    (build l h).field u = value l u := by
  by_cases hz : u = 0
  · subst u; simp [Game.field, build]
  have he : (u - 1) / 5 < n l := by omega
  rw [Game.field, ite_eq_right hz, dite_eq_left (show (u - 1) / 5 < (build l h).n from he)]
  split
  · change value l (5 * ((u - 1) / 5) + (u - 1) % 5 + 1) = value l u
    congr 1
    omega
  · change (value l (5 * ((u - 1) / 5) + 4 + 1) : ZMod (value l 0)).val = value l u
    rw [ZMod.val_natCast_of_lt (h.2.2.2 ⟨_, he⟩)]
    change value l (5 * ((u - 1) / 5) + 4 + 1) = value l u
    congr 1
    omega

theorem wire_build (l : Tape) (h : valid l) : (build l h).wire = l := by
  have hs : (build l h).fields.length = 5 * n l + 1 := by simp [Game.fields, build]
  refine frame_value l (build l h).fields h.1 (by rw [hs]; exact h.2.2.1) ?_
  intro u hu
  have he : (build l h).fields[u] = (build l h).field u := by simp only [Game.fields, List.getElem_ofFn]
  rw [he, build_field l h u (by omega)]

theorem valid_iff (l : Tape) : valid l ↔ ∃ s : Game, s.wire = l := by
  constructor
  · intro h
    exact ⟨build l h, wire_build l h⟩
  · rintro ⟨s, rfl⟩
    exact valid_wire s


/-! ## A uniform program for the format check

We first verify the unary prefix and the exact layout. Only the successful
branch decodes the target entries. The inferred row count is positive on
that branch, so the strict target tests imply positivity of the modulus.
-/

def shaped (l : Tape) : Prop := 0 < k l ∧ 0 < n l ∧ l.length = size l
instance (l : Tape) : Decidable (shaped l) := by unfold shaped; infer_instance

def targets (l : Tape) : Prop :=
  ∀ e : Fin (n l), value l (5 * e.val + 4 + 1) < value l 0
instance (l : Tape) : Decidable (targets l) := by unfold targets; infer_instance

theorem valid_parts (l : Tape) : valid l ↔ shaped l ∧ targets l := by
  simp only [valid, shaped, targets, and_assoc]

private theorem room (l : Tape) : 5 * l.length + 8 ≤ width l := by
  unfold width Wire.width
  nlinarith

theorem length_le (l : Tape) : l.length ≤ width l := by have := room l; omega

theorem size_le (l : Tape) : size l ≤ width l := by
  have hn := n_le l
  have hk := k_le l
  unfold size width Wire.width
  have hm := Nat.mul_le_mul (show 5 * n l + 1 ≤ 5 * l.length + 1 by omega) hk
  nlinarith

section Uniform
variable {ι κ : Type} {g : Env ι} {h : Env κ} {l : ι → Tape} {x y : ι → ℕ}

private def env (l : ι → Tape) : Env ι where
  w i := width (l i)
  mem i := input (l i)
  ok i := by have := room (l i); omega

private def five (g : Env ι) : C g (fun _ => D.n 5) :=
  let two := C.nadd (C.one g) (C.one g) (fun i => by have := g.ok i; omega)
  let four := C.nadd two two (fun i => by have := g.ok i; omega)
  C.nadd four (C.one g) (fun i => by have := g.ok i; omega)

private def subN (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i ≤ g.w i) (hy : ∀ i, y i ≤ g.w i) :
    C g (fun i => D.n (x i - y i)) :=
  C.bin .sub cx cy (fun i => small (hx i)) (fun i => small (hy i))
    (fun i => small ((Nat.sub_le _ _).trans (hx i)))

private def mulN (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i ≤ g.w i) (hy : ∀ i, y i ≤ g.w i) (hz : ∀ i, x i * y i ≤ g.w i) :
    C g (fun i => D.n (x i * y i)) :=
  C.bin .mul cx cy (fun i => small (hx i)) (fun i => small (hy i)) (fun i => small (hz i))

private def ltN (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i < 2 ^ g.w i) (hy : ∀ i, y i < 2 ^ g.w i) :
    C g (fun i => bit (decide (x i < y i))) := by
  let c := C.bin .lt cx cy hx hy (fun i => by
    have := g.ok i
    simp only [Op.eval]
    split <;> exact small (by omega))
  exact c.congr fun i => by by_cases h : x i < y i <;> simp [Op.eval, bit, h]

private def eqN (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i ≤ g.w i) (hy : ∀ i, y i ≤ g.w i) :
    C g (fun i => bit (decide (x i = y i))) := by
  let c := C.bin .eq cx cy (fun i => small (hx i)) (fun i => small (hy i)) (fun i => by
    have := g.ok i
    simp only [Op.eval]
    split <;> exact small (by omega))
  exact c.congr fun i => by by_cases h : x i = y i <;> simp [Op.eval, bit, h]

private def both {a b : ι → Bool} (ca : C g (fun i => bit (a i))) (cb : C g (fun i => bit (b i))) :
    C g (fun i => bit (a i && b i)) :=
  (C.sel (x := fun i => (a i).toNat) ca (C.zero g) cb).congr fun i => by cases a i <;> rfl

private structure Scan (g : Env ι) (l : ι → Tape) where
  hw : ∀ i, width (l i) = g.w i
  cl : C g (fun i => input (l i))

private def Scan.base (l : ι → Tape) : Scan (env l) l := ⟨fun _ => rfl, C.input _⟩

private def Scan.wk (a : Scan g l) {e : κ → ι} (s : Shift g h e) :
    Scan h (fun i => l (e i)) :=
  ⟨fun i => (a.hw _).trans (s.eq i), a.cl.wk s⟩

private theorem Scan.len (a : Scan g l) (i : ι) : (l i).length ≤ g.w i :=
  (length_le _).trans_eq (a.hw i)

private theorem Scan.kBound (a : Scan g l) (i : ι) : k (l i) ≤ g.w i :=
  (k_le _).trans (a.len i)

private theorem Scan.nBound (a : Scan g l) (i : ι) : n (l i) ≤ g.w i :=
  (n_le _).trans (a.len i)

private theorem Scan.headerBound (a : Scan g l) (i : ι) : k (l i) + 1 ≤ g.w i := by
  rw [← a.hw]
  have := room (l i)
  have := k_le (l i)
  omega

private theorem Scan.fieldsBound (a : Scan g l) (i : ι) : 5 * n (l i) + 1 ≤ g.w i := by
  rw [← a.hw]
  have := room (l i)
  have := n_le (l i)
  omega

private def Scan.lengthCode (a : Scan g l) :
    C g (fun i => D.n (l i).length) := arrayLength l a.len a.cl

private def Scan.kCode (a : Scan g l) : C g (fun i => D.n (k (l i))) := counter l a.len a.cl

private def Scan.headCode (a : Scan g l) : C g (fun i => D.n (k (l i) + 1)) :=
  C.nadd a.kCode (C.one g) a.headerBound

private def Scan.nCode (a : Scan g l) : C g (fun i => D.n (n (l i))) := by
  let c := subN a.lengthCode a.headCode a.len a.headerBound
  have hl (i : ι) : (l i).length - (k (l i) + 1) ≤ g.w i :=
    (Nat.sub_le _ _).trans (a.len i)
  let fields := C.ndiv c a.kCode (fun i => small (hl i)) (fun i => small (a.kBound i))
  have hf (i : ι) : ((l i).length - (k (l i) + 1)) / k (l i) ≤ g.w i :=
    (Nat.div_le_self _ _).trans (hl i)
  let body := subN fields (C.one g) hf (fun i => by have := g.ok i; omega)
  exact C.ndiv body (five g) (fun i => small ((Nat.sub_le _ _).trans (hf i)))
    (fun i => small (by have := g.ok i; omega))

private def Scan.sizeCode (a : Scan g l) : C g (fun i => D.n (size (l i))) := by
  let body := mulN (five g) a.nCode (fun i => by have := g.ok i; omega) a.nBound
    (fun i => by have := a.fieldsBound i; omega)
  let fields := C.nadd body (C.one g) a.fieldsBound
  have hs (i : ι) : size (l i) ≤ g.w i := (size_le _).trans_eq (a.hw i)
  let pay := mulN fields a.kCode a.fieldsBound a.kBound
    (fun i => (Nat.le_add_left _ _).trans (hs i))
  exact C.nadd a.headCode pay hs

private def Scan.shapeCode (a : Scan g l) : C g (fun i => bit (decide (shaped (l i)))) := by
  let hk := ltN (C.zero g) a.kCode (fun _ => Nat.two_pow_pos _) (fun i => small (a.kBound i))
  let hn := ltN (C.zero g) a.nCode (fun _ => Nat.two_pow_pos _) (fun i => small (a.nBound i))
  let eq := eqN a.lengthCode a.sizeCode a.len (fun i => (size_le _).trans_eq (a.hw i))
  exact (both hk (both hn eq)).congr fun i => by simp only [shaped, Bool.decide_and]



private def Scan.valueCode (a : Scan g l) (hs : ∀ i, shaped (l i))
    (u : ι → ℕ) (hu : ∀ i, u i ≤ 5 * n (l i)) (cu : C g (fun i => D.n (u i))) :
    C g (fun i => D.n (value (l i) (u i))) := by
  let start i := k (l i) + 1 + u i * k (l i)
  have he (i : ι) : start i + k (l i) ≤ (l i).length := by
    have hm := Nat.mul_le_mul_right (k (l i)) (Nat.add_le_add_right (hu i) 1)
    rw [Nat.add_mul, one_mul] at hm
    rw [(hs i).2.2, size]
    unfold start
    omega
  have hb (i : ι) : start i ≤ g.w i :=
    (Nat.le_add_right _ _).trans ((he i).trans (a.len i))
  let p := mulN cu a.kCode (fun i => by have := hu i; have := a.fieldsBound i; omega)
    a.kBound (fun i => (Nat.le_add_left _ _).trans (hb i))
  let s := C.nadd a.headCode p hb
  exact (reader l start (fun i => k (l i)) a.len he a.cl s a.kCode).congr
    fun i => congrArg D.n (value_read _ _).symm

private theorem Scan.valueFit (a : Scan g l) (i : ι) (u : ℕ) :
    value (l i) u < 2 ^ g.w i :=
  (value_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (a.kBound i))

private def Scan.targetBit (a : Scan g l) (hs : ∀ i, shaped (l i))
    (e : ∀ i, Fin (n (l i))) (ce : C g (fun i => D.n (e i).val)) :
    C g (fun i => bit (decide (value (l i) (5 * (e i).val + 4 + 1) < value (l i) 0))) := by
  let u i := 5 * (e i).val + 4 + 1
  have hu (i : ι) : u i ≤ 5 * n (l i) := by unfold u; have := (e i).isLt; omega
  have hw (i : ι) : u i ≤ g.w i := by have := hu i; have := a.fieldsBound i; omega
  let c := mulN (five g) ce (fun i => by have := g.ok i; omega)
    (fun i => (e i).isLt.le.trans (a.nBound i)) (fun i => by
      have hh := hw i
      unfold u at hh
      omega)
  let cu := C.nadd c (five g) hw
  let left := a.valueCode hs u hu cu
  let right := a.valueCode hs (fun _ => 0) (fun _ => Nat.zero_le _) (C.zero g)
  exact ltN left right (fun i => a.valueFit i _) (fun i => a.valueFit i _)

private def checks (l : Tape) :=
  List.ofFn fun e : Fin (n l) => decide (value l (5 * e.val + 4 + 1) < value l 0)

private theorem all_bits (xs : Tape) :
    xs.foldl (· && ·) true = true ↔ ∀ b ∈ xs, b = true := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.and_eq_true, ih]
    simp [or_imp, forall_and]

private theorem checks_eq (l : Tape) : (checks l).foldl (· && ·) true = decide (targets l) := by
  apply Bool.eq_iff_iff.mpr
  rw [all_bits, decide_eq_true_iff]
  constructor
  · intro h e
    exact decide_eq_true_iff.mp (h _ (List.mem_ofFn.mpr ⟨e, rfl⟩))
  · intro h b hb
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hb
    exact decide_eq_true_iff.mpr (h e)

private def Scan.targetsCode (a : Scan g l) (hs : ∀ i, shaped (l i)) :
    C g (fun i => bit (decide (targets (l i)))) := by
  let f i (e : Fin (n (l i))) :=
    bit (decide (value (l i) (5 * e.val + 4 + 1) < value (l i) 0))
  let c := C.tab (fun i => n (l i)) f a.nBound a.nCode
    (fun k s e ce => (a.wk s).targetBit (fun i => hs (k i)) e ce)
  let cs : C g (fun i => input (checks (l i))) := c.congr fun i => by
    simp only [input, encL, checks, List.map_ofFn]
    rfl
  let z := C.foldL (fun _ => bit) (fun _ => bit) (fun i => checks (l i))
    (fun _ => true) (fun _ => (· && ·))
    (fun i => by simpa [checks] using a.nBound i) cs (C.one g)
    (fun _ _ _ _ _ ca cb => both ca cb)
  exact z.congr fun i => congrArg bit (checks_eq _)

end Uniform

private def shapeTest : P := (Scan.base (id : Tape → Tape)).shapeCode.code

private def targetTest : P :=
  let v : {l : Tape // shaped l} → Tape := Subtype.val
  ((Scan.base v).targetsCode (fun i => i.property)).code

private theorem shapeTest_spec (l : Tape) :
    shapeTest.run (width l) (input l) = bit (decide (shaped l)) :=
  (Scan.base (id : Tape → Tape)).shapeCode.spec l

private theorem targetTest_spec (l : Tape) (h : shaped l) :
    targetTest.run (width l) (input l) = bit (decide (targets l)) :=
  ((Scan.base (Subtype.val : {l : Tape // shaped l} → Tape)).targetsCode
    (fun i => i.property)).spec ⟨l, h⟩

/-- A fixed program on all strings, including strings with no delimiter
and strings whose last row is truncated. -/
def program : P := .choose shapeTest .zero targetTest

theorem program_spec (l : Tape) :
    program.run (Wire.width l.length) (input l) = bit (decide (valid l)) := by
  change program.run (width l) (input l) = _
  rw [program, P.run, shapeTest_spec]
  by_cases h : shaped l
  · rw [decide_eq_true h]
    change targetTest.run (width l) (input l) = _
    rw [targetTest_spec l h]
    exact congrArg bit (Bool.eq_iff_iff.mpr (by simp [valid_parts, h]))
  · rw [decide_eq_false h, decide_eq_false (show ¬ valid l from fun hv => h ((valid_parts l).mp hv).1)]
    rfl

theorem program_iff (l : Tape) :
    program.run (Wire.width l.length) (input l) = D.n 1 ↔ ∃ s : Game, s.wire = l := by
  rw [program_spec, ← valid_iff]
  simp [bit]

theorem program_on_wire (s : Game) :
    program.run (Wire.width s.wire.length) (input s.wire) = D.n 1 :=
  (program_iff _).mpr ⟨s, rfl⟩

theorem program_invalid (l : Tape) (h : ¬ ∃ s : Game, s.wire = l) :
    program.run (Wire.width l.length) (input l) = D.n 0 := by
  rw [program_spec, decide_eq_false (show ¬ valid l from fun hv => h ((valid_iff l).mp hv))]
  rfl

#print axioms valid_iff
#print axioms program_spec
#print axioms program_iff
#print axioms program_invalid


/-- Public subroutines for the decoder of accepted tables. -/
def countN {ι : Type} {g : Env ι} (l : ι → Tape) (hw : ∀ i, width (l i) = g.w i)
    (cl : C g (fun i => input (l i))) : C g (fun i => D.n (n (l i))) :=
  (Scan.mk hw cl).nCode

def getField {ι : Type} {g : Env ι} (l : ι → Tape) (hw : ∀ i, width (l i) = g.w i)
    (cl : C g (fun i => input (l i))) (hs : ∀ i, shaped (l i))
    (u : ι → ℕ) (hu : ∀ i, u i ≤ 5 * n (l i)) (cu : C g (fun i => D.n (u i))) :
    C g (fun i => D.n (value (l i) (u i))) :=
  (Scan.mk hw cl).valueCode hs u hu cu

end Bits.CheckInput
