import Bits.Ops

/-!
A compiler from unsigned scalar operations to Boolean circuits.

A gate has three references and an eight-bit truth table. References
point backwards, with zero denoting the latest available wire. Constants
and fan-out need no gates. Both operands of every arithmetic operation
are binary words, with the least significant bit first. The generated
gate list depends on the opcode and width alone.

Internally a word or bit is indexed by the function it computes on a
whole family of inputs `σ`. These indices are used in proofs only.
-/

namespace Bits

/-- An explicit finite truth table, in lexicographic order. -/
structure Table where
  v000 : Bool
  v001 : Bool
  v010 : Bool
  v011 : Bool
  v100 : Bool
  v101 : Bool
  v110 : Bool
  v111 : Bool
  deriving Repr

def Table.ofFun (f : Bool → Bool → Bool → Bool) : Table :=
  ⟨f false false false, f false false true, f false true false, f false true true,
   f true false false, f true false true, f true true false, f true true true⟩

def Table.eval (t : Table) (a b c : Bool) : Bool :=
  match a, b, c with
  | false, false, false => t.v000
  | false, false, true => t.v001
  | false, true, false => t.v010
  | false, true, true => t.v011
  | true, false, false => t.v100
  | true, false, true => t.v101
  | true, true, false => t.v110
  | true, true, true => t.v111

@[simp] theorem Table.ofFun_eval (f : Bool → Bool → Bool → Bool) (a b c : Bool) :
    (ofFun f).eval a b c = f a b c := by cases a <;> cases b <;> cases c <;> rfl

inductive Ref where
  | lit (b : Bool)
  | idx (i : ℕ)
  deriving Repr

structure Gate where
  table : Table
  a : Ref
  b : Ref
  c : Ref
  deriving Repr

/-- Number of available wires and their values. -/
structure Mem where
  top : ℕ
  read : ℕ → Bool

instance : CoeFun Mem (fun _ => ℕ → Bool) := ⟨Mem.read⟩

def Ref.fits (n : ℕ) : Ref → Prop
  | .lit _ => True
  | .idx i => i < n

def Gate.fits (n : ℕ) (g : Gate) : Prop :=
  g.a.fits n ∧ g.b.fits n ∧ g.c.fits n

/-- At each step all three inputs are either literals or previously
existing wires. This is stronger than a bound on the final wire numbers. -/
def Wired : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => g.fits n ∧ Wired (n+1) gs

theorem Wired.append {n : ℕ} {gs hs : List Gate} (a : Wired n gs)
    (b : Wired (n + gs.length) hs) : Wired n (gs ++ hs) := by
  induction gs generalizing n with
  | nil => exact b
  | cons g gs ih =>
    rw [Wired] at a
    rw [List.cons_append, Wired]
    exact ⟨a.1, ih a.2 (by simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using b)⟩

def Ref.eval (r : Ref) (m : Mem) : Bool :=
  match r with
  | .lit b => b
  | .idx i => m i

/-- The gate output is evaluated before it is stored. Future reads of
this wire do not recompute the expression producing its bit. -/
@[noinline] def Mem.cons (m : Mem) (b : Bool) : Mem :=
  ⟨m.top + 1, fun
    | 0 => b
    | i + 1 => m i⟩

def Gate.step (m : Mem) (g : Gate) : Mem :=
  m.cons (g.table.eval (g.a.eval m) (g.b.eval m) (g.c.eval m))

def runGates (gs : List Gate) (m : Mem) : Mem := gs.foldl Gate.step m

theorem runGates_top (gs : List Gate) (m : Mem) :
    (runGates gs m).top = m.top + gs.length := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    change (runGates gs (Gate.step m g)).top = _
    rw [ih, List.length_cons]
    change m.top + 1 + gs.length = _
    omega

def decode (m : Mem) : List Ref → ℕ
  | [] => 0
  | a :: as => 2 * decode m as + (a.eval m).toNat

structure Circuit where
  gates : List Gate
  output : List Ref
  deriving Repr

def Circuit.eval (c : Circuit) (m : Mem) : ℕ := decode (runGates c.gates m) c.output

namespace Binary

variable {σ : Type} {Γ : σ → Mem} {f g h : σ → ℕ} {u v t : σ → Bool} {w n k : ℕ}

def shift (d : ℕ) : Ref → Ref
  | .lit b => .lit b
  | .idx i => .idx (i + d)

theorem shift_fits {r : Ref} {m : Mem} (gs : List Gate) (h : r.fits m.top) :
    (shift gs.length r).fits (runGates gs m).top := by
  rw [runGates_top]
  cases r with
  | lit => trivial
  | idx i => exact Nat.add_lt_add_right h _

theorem shift_eval (gs : List Gate) (m : Mem) (r : Ref) :
    (shift gs.length r).eval (runGates gs m) = r.eval m := by
  induction gs generalizing m r with
  | nil => cases r <;> rfl
  | cons g gs ih =>
    cases r with
    | lit => rfl
    | idx i =>
      simpa only [shift, Ref.eval, List.length_cons, Nat.add_succ, Nat.succ_add,
        runGates, List.foldl_cons, Gate.step, Mem.cons] using ih (Gate.step m g) (.idx (i+1))

theorem shift_decode (gs : List Gate) (m : Mem) (xs : List Ref) :
    decode (runGates gs m) (xs.map (shift gs.length)) = decode m xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, decode, ih, shift_eval]

theorem bit_bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem decode_bound (m : Mem) (xs : List Ref) : decode m xs < 2 ^ xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih =>
    have := bit_bound (a.eval m)
    rw [decode, List.length_cons, pow_succ]
    omega

def digit (x : ℕ) : Bool := decide (x % 2 = 1)

@[simp] theorem digit_toNat (x : ℕ) : (digit x).toNat = x % 2 := by
  unfold digit
  by_cases h : x % 2 = 1
  · simp [h]
  · have hz : x % 2 = 0 := by omega
    simp [hz]

structure Bit (Γ : σ → Mem) (u : σ → Bool) where
  ref : Ref
  valid : ∀ s, ref.eval (Γ s) = u s
  safe : ∀ s, ref.fits (Γ s).top

structure Word (Γ : σ → Mem) (w : ℕ) (f : σ → ℕ) where
  refs : List Ref
  width : refs.length = w
  valid : ∀ s, decode (Γ s) refs = f s
  safe : ∀ s r, r ∈ refs → r.fits (Γ s).top

def Bit.const (Γ : σ → Mem) (b : Bool) : Bit Γ (fun _ => b) := ⟨.lit b, fun _ => rfl, fun _ => trivial⟩

def Bit.relabel (b : Bit Γ u) (he : ∀ s, u s = v s) : Bit Γ v :=
  ⟨b.ref, fun s => (b.valid s).trans (he s), b.safe⟩

def Word.relabel (x : Word Γ w f) (he : ∀ s, f s = g s) : Word Γ w g :=
  ⟨x.refs, x.width, fun s => (x.valid s).trans (he s), x.safe⟩

def Word.empty (Γ : σ → Mem) (hz : ∀ s, f s = 0) : Word Γ 0 f :=
  ⟨[], rfl, fun s => (hz s).symm, by simp⟩

def Word.cons (b : Bit Γ u) (x : Word Γ w f) (he : ∀ s, g s = 2 * f s + (u s).toNat) :
    Word Γ (w+1) g :=
  ⟨b.ref :: x.refs, by rw [List.length_cons, x.width],
   (fun s => by rw [decode, b.valid, x.valid, he]), by
    intro s r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact b.safe s
    · exact x.safe s _ hr⟩

theorem Word.bound (x : Word Γ w f) (s : σ) : f s < 2 ^ w := by
  simpa only [x.valid, x.width] using decode_bound (Γ s) x.refs

theorem decode_head (m : Mem) (xs : List Ref) :
    (xs.headD (.lit false)).eval m = digit (decode m xs) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have hb (b : Bool) : b = digit (2 * decode m xs + b.toNat) := by
      cases b <;> simp [digit, Nat.add_mod]
    exact hb (a.eval m)

theorem decode_tail (m : Mem) (xs : List Ref) :
    decode m xs.tail = decode m xs / 2 := by
  cases xs with
  | nil => simp [decode]
  | cons a xs =>
    have := bit_bound (a.eval m)
    rw [List.tail_cons, decode]
    omega

def Word.low (x : Word Γ w f) : Bit Γ (fun s => digit (f s)) :=
  ⟨x.refs.headD (.lit false), (fun s => by rw [decode_head, x.valid]), by
    intro s
    cases h : x.refs with
    | nil => trivial
    | cons a xs => exact x.safe s a (by simp [h])⟩

def Word.high (x : Word Γ w f) : Word Γ (w - 1) (fun s => f s / 2) :=
  ⟨x.refs.tail, by rw [List.length_tail, x.width], (fun s => by rw [decode_tail, x.valid]),
   fun s r hr => x.safe s r (List.mem_of_mem_tail hr)⟩

/-- Rewiring and zero extension are free. Dropping high bits is permitted
only with a proof that the represented natural number still fits. -/
def Word.resize {f : σ → ℕ} {w : ℕ} (x : Word Γ w f) (n : ℕ) (hf : ∀ s, f s < 2 ^ n) : Word Γ n f :=
  match n with
  | 0 => Word.empty Γ (fun s => by have := hf s; simp_all)
  | k+1 =>
    have hh : ∀ s, f s / 2 < 2^k := by
      intro s
      have := hf s
      rw [pow_succ] at this
      omega
    Word.cons x.low (x.high.resize k hh) fun s => by rw [digit_toNat]; omega

def Word.pad (x : Word Γ w f) (n : ℕ) (h : w ≤ n) : Word Γ n f :=
  x.resize n fun s => lt_of_lt_of_le (x.bound s) (Nat.pow_le_pow_right (by decide) h)

def Word.zero (Γ : σ → Mem) (w : ℕ) : Word Γ w (fun _ => 0) :=
  (Word.empty (f := fun _ => 0) Γ (fun _ => rfl)).pad w (Nat.zero_le _)

def Bit.word (b : Bit Γ u) : Word Γ 1 (fun s => (u s).toNat) :=
  Word.cons b (Word.zero Γ 0) fun _ => by simp

/-- Lifting a family of memories through a straight-line block. -/
def after (gs : List Gate) (Γ : σ → Mem) : σ → Mem := fun s => runGates gs (Γ s)

theorem after_append (gs hs : List Gate) (Γ : σ → Mem) :
    after (gs ++ hs) Γ = after hs (after gs Γ) := by
  funext s
  simp only [after, runGates, List.foldl_append]

/-- A block of at most `budget` Boolean gates. The output type can include
several words and bits, all in the extended memory. -/
structure Block (Γ : σ → Mem) (budget : ℕ) (P : (σ → Mem) → Type) where
  gates : List Gate
  bound : gates.length ≤ budget
  out : P (after gates Γ)
  wired : ∀ s, Wired (Γ s).top gates
  /-- Count block construction, composition and output-selection actions. -/
  visits : ℕ

variable {P Q : (σ → Mem) → Type}

def Block.pure (p : P Γ) : Block Γ n P := ⟨[], Nat.zero_le _, p, (fun _ => trivial), 1⟩

def Block.bit (p : Block Γ n P) (b : Bit Γ u) : Bit (after p.gates Γ) u :=
  ⟨shift p.gates.length b.ref, (fun s => (shift_eval p.gates (Γ s) _).trans (b.valid s)),
   fun s => shift_fits p.gates (b.safe s)⟩

def Block.word (p : Block Γ n P) (x : Word Γ w f) : Word (after p.gates Γ) w f :=
  ⟨x.refs.map (shift p.gates.length), by rw [List.length_map, x.width],
   (fun s => (shift_decode p.gates (Γ s) _).trans (x.valid s)), by
    intro s r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact shift_fits p.gates (x.safe s a ha)⟩

def Block.finish (p : Block Γ n P) (q : Q (after p.gates Γ)) : Block Γ n Q :=
  ⟨p.gates, p.bound, q, p.wired, p.visits + 1⟩

def Block.weaken (p : Block Γ n P) (h : n ≤ k) : Block Γ k P :=
  ⟨p.gates, p.bound.trans h, p.out, p.wired, p.visits + 1⟩

def Block.follow (p : Block Γ n P) (q : Block (after p.gates Γ) k Q) : Block Γ (n+k) Q :=
  ⟨p.gates ++ q.gates, by rw [List.length_append]; exact Nat.add_le_add p.bound q.bound,
   (by rw [after_append]; exact q.out), (fun s => (p.wired s).append (by
     simpa only [after, runGates_top] using q.wired s)), p.visits + q.visits + 1⟩

def gate (F : Bool → Bool → Bool → Bool) (a : Bit Γ u) (b : Bit Γ v) (c : Bit Γ t) :
    Block Γ 1 (fun Δ => Bit Δ (fun s => F (u s) (v s) (t s))) :=
  ⟨[⟨Table.ofFun F, a.ref, b.ref, c.ref⟩], le_rfl, .mk (.idx 0) (fun s => by
    change (Table.ofFun F).eval (a.ref.eval (Γ s)) (b.ref.eval (Γ s)) (c.ref.eval (Γ s)) = _
    rw [Table.ofFun_eval, a.valid, b.valid, c.valid]) (fun s => Nat.zero_lt_succ (Γ s).top),
   (fun s => ⟨⟨a.safe s, b.safe s, c.safe s⟩, trivial⟩), 1⟩


/-! ### Linear-size primitives -/

def chooseBit (a b c : Bool) : Bool := if a then b else c

theorem choose_decomposition (a : Bool) (x y : ℕ) :
    (if a then x else y) =
      2 * (if a then x/2 else y/2) + (chooseBit a (digit x) (digit y)).toNat := by
  cases a <;> simp [chooseBit] <;> omega

/-- Controlled selection consumes one gate per output bit. -/
def mux {Γ : σ → Mem} {f g : σ → ℕ} {w : ℕ}
    (b : Bit Γ u) (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ w (fun Δ => Word Δ w (fun s => if u s then f s else g s)) :=
  match w with
  | 0 => by
    refine Block.pure (Word.empty Γ (fun s => ?_))
    have hx := x.bound s
    have hy := y.bound s
    split <;> omega
  | n+1 => by
    let a := gate chooseBit b x.low y.low
    let r := mux (w := n) (a.bit b) (a.word x.high) (a.word y.high)
    refine (a.follow (r.finish ?_)).weaken (by omega)
    exact Word.cons (r.bit a.out) r.out fun s => choose_decomposition _ _ _

def addBit (a b c : Bool) : Bool := digit (a.toNat + b.toNat + c.toNat)
def carry (a b c : Bool) : Bool := decide (2 ≤ a.toNat + b.toNat + c.toNat)

theorem decide_nat (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by by_cases hp : p <;> simp [hp]

theorem add_decomposition (x y : ℕ) (b : Bool) :
    x + y + b.toNat =
      2 * (x / 2 + y / 2 + (carry (digit x) (digit y) b).toNat) +
      (addBit (digit x) (digit y) b).toNat := by
  simp only [carry, addBit, digit_toNat]
  have := bit_bound b
  rw [decide_nat]
  split <;> omega

/-- One sum gate and one carry gate per input position. -/
def adder {Γ : σ → Mem} {f g : σ → ℕ} {u : σ → Bool} {w : ℕ}
    (b : Bit Γ u) (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w) (fun Δ => Word Δ (w+1) (fun s => f s + g s + (u s).toNat)) :=
  match w with
  | 0 => by
    refine Block.pure (b.word.relabel (fun s => ?_))
    have hx := x.bound s
    have hy := y.bound s
    omega
  | n+1 => by
    let a := gate addBit x.low y.low b
    let c := gate carry (a.bit x.low) (a.bit y.low) (a.bit b)
    let r := adder (w := n) c.out (c.word (a.word x.high)) (c.word (a.word y.high))
    refine (a.follow (c.follow (r.finish ?_))).weaken (by omega)
    exact Word.cons (r.bit (c.bit a.out)) r.out fun s => add_decomposition _ _ _

def add (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w) (fun Δ => Word Δ (w+1) (fun s => f s + g s)) := by
  let a := adder (Bit.const Γ false) x y
  exact a.finish (a.out.relabel fun s => by simp)

def subBit (a b c : Bool) : Bool := digit (a.toNat + 2 - b.toNat - c.toNat)
def borrow (a b c : Bool) : Bool := decide (a.toNat < b.toNat + c.toNat)

/-- Nonnegative difference modulo the current word length, including
the case of an extra borrow into the lowest bit. -/
def wrapped (n x y : ℕ) : ℕ := if x < y then x + 2^n - y else x - y

theorem borrow_spec (x y : ℕ) (b : Bool) :
    decide (x / 2 < y / 2 + (borrow (digit x) (digit y) b).toNat) =
    decide (x < y + b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, borrow, digit_toNat, decide_nat]
  have := bit_bound b
  split <;> omega

theorem sub_decomposition (n x y : ℕ) (b : Bool) (hy : y < 2^(n+1)) :
    wrapped (n+1) x (y + b.toNat) =
      2 * wrapped n (x / 2) (y / 2 + (borrow (digit x) (digit y) b).toNat) +
        (subBit (digit x) (digit y) b).toNat := by
  rw [pow_succ] at hy
  simp only [wrapped, pow_succ, subBit, borrow, digit_toNat, decide_nat]
  have := bit_bound b
  split_ifs <;> omega

/-- Ripple-borrow subtraction returns both the underflow bit and
the wrapped difference. -/
def subtractor {Γ : σ → Mem} {f g : σ → ℕ} {u : σ → Bool} {w : ℕ}
    (b : Bit Γ u) (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w) (fun Δ =>
      Bit Δ (fun s => decide (f s < g s + (u s).toNat)) ×
      Word Δ w (fun s => wrapped w (f s) (g s + (u s).toNat))) :=
  match w with
  | 0 => by
    refine Block.pure ⟨b.relabel (fun s => ?_), Word.empty Γ (fun s => ?_)⟩
    · have hx : f s = 0 := by have := x.bound s; omega
      have hy : g s = 0 := by have := y.bound s; omega
      simp only [hx, hy]
      cases u s <;> rfl
    · have hx : f s = 0 := by have := x.bound s; omega
      have hy : g s = 0 := by have := y.bound s; omega
      simp only [hx, hy]
      cases u s <;> rfl
  | n+1 => by
    let a := gate subBit x.low y.low b
    let c := gate borrow (a.bit x.low) (a.bit y.low) (a.bit b)
    let r := subtractor (w := n) c.out (c.word (a.word x.high)) (c.word (a.word y.high))
    refine (a.follow (c.follow (r.finish ?_))).weaken (by omega)
    exact ⟨r.out.1.relabel (fun s => borrow_spec _ _ _),
      Word.cons (r.bit (c.bit a.out)) r.out.2
        (fun s => sub_decomposition n _ _ _ (y.bound s))⟩

def diff (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w) (fun Δ =>
      Bit Δ (fun s => decide (f s < g s)) × Word Δ w (fun s => wrapped w (f s) (g s))) := by
  let a := subtractor (Bit.const Γ false) x y
  exact a.finish ⟨a.out.1.relabel (fun s => by simp), a.out.2.relabel (fun s => by simp)⟩

def sub (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (3*w) (fun Δ => Word Δ w (fun s => f s - g s)) := by
  let d := diff x y
  let m := mux d.out.1 (Word.zero _ w) d.out.2
  refine (d.follow (m.finish (m.out.relabel ?_))).weaken (by omega)
  intro s
  simp only [decide_eq_true_eq, wrapped]
  split <;> omega

def lt (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w) (fun Δ => Bit Δ (fun s => decide (f s < g s))) :=
  let d := diff x y
  d.finish d.out.1

def le (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w + 1) (fun Δ => Bit Δ (fun s => decide (f s ≤ g s))) := by
  let l := lt y x
  let b := gate (fun a _ _ => !a) l.out l.out l.out
  refine l.follow (b.finish (b.out.relabel ?_))
  intro s
  apply Bool.eq_iff_iff.mpr
  simp

def eq (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (4*w + 1) (fun Δ => Bit Δ (fun s => decide (f s = g s))) := by
  let a := lt x y
  let b := lt (a.word y) (a.word x)
  let c := gate (fun p q _ => !(p || q)) (b.bit a.out) b.out b.out
  refine (a.follow (b.follow (c.finish (c.out.relabel ?_)))).weaken (by omega)
  intro s
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

def select (x : Word Γ w f) (y : Word Γ w g) (z : Word Γ w h) :
    Block Γ (3*w) (fun Δ => Word Δ w (fun s => if f s = 0 then h s else g s)) := by
  let l := lt (Word.zero Γ w) x
  let m := mux l.out (l.word y) (l.word z)
  refine (l.follow (m.finish (m.out.relabel ?_))).weaken (by omega)
  intro s
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-! ### Shift-and-add multiplication -/

theorem mul_decomposition (x y : ℕ) :
    2 * (x / 2 * y) + (if digit x then y else 0) = x * y := by
  have he : x = 2 * (x / 2) + (digit x).toNat := by rw [digit_toNat]; omega
  calc
    _ = (2 * (x / 2) + (digit x).toNat) * y := by
      cases digit x <;> simp [add_mul, mul_assoc]
    _ = _ := congrArg (· * y) he.symm

theorem product_fits (x : Word Γ n f) (y : Word Γ w g) (s : σ) : f s * g s < 2^(w+n) := by
  rw [pow_add, Nat.mul_comm (2^w)]
  exact Nat.mul_lt_mul_of_lt_of_lt (x.bound s) (y.bound s)

/-- Each of the `n` stages uses a word selector and a double-width
adder. During recursion `n` counts the digits left in the multiplier. -/
def mul {f : σ → ℕ} {n : ℕ} (x : Word Γ n f) (y : Word Γ w g) (hn : n ≤ w) :
    Block Γ (n * (5*w)) (fun Δ => Word Δ (w+n) (fun s => f s * g s)) :=
  match n with
  | 0 => by
    refine Block.pure ((Word.zero _ (w+0)).relabel ?_)
    intro s
    have hz : f s = 0 := by have := x.bound s; omega
    simp [hz]
  | k+1 => by
    let r := mul (n := k) x.high y (by omega)
    let a := mux (r.bit x.low) (r.word y) (Word.zero _ w)
    let sh : Word _ (w+k+1) (fun s => 2 * (f s / 2 * g s)) :=
      Word.cons (Bit.const _ false) (a.word r.out) fun _ => by simp
    let p := add sh (a.out.pad (w+k+1) (by omega))
    refine (r.follow (a.follow (p.finish ?_))).weaken ?_
    · let v := p.out.relabel (g := fun s => f s * g s) (fun s => mul_decomposition _ _)
      exact v.resize _ (product_fits x y)
    · rw [Nat.succ_mul k (5*w)]
      omega

/-! ### Restoring binary division, including a zero divisor -/

def trial (x y : ℕ) : ℕ := 2 * (x / 2 % y) + (digit x).toNat

def takeStep (a b : Bool) : Bool := a && !b

def quotientBit (x y : ℕ) : Bool :=
  takeStep (decide (0 < y)) (decide (trial x y < y))

theorem trial_eq (x y : ℕ) : trial x y + y * (2 * (x / 2 / y)) = x := by
  unfold trial
  rw [digit_toNat, ← mul_assoc y, Nat.mul_comm y 2, mul_assoc]
  have := Nat.mod_add_div (x / 2) y
  omega

theorem div_decomposition (w x y : ℕ) :
    x / y = 2 * (x / 2 / y) + (quotientBit x y).toNat ∧
    x % y = if quotientBit x y then wrapped w (trial x y) y else trial x y := by
  by_cases hz : y = 0
  · subst y
    simp [trial, quotientBit, takeStep]
    omega
  have hy : 0 < y := Nat.pos_of_ne_zero hz
  have he := trial_eq x y
  have ht : trial x y < 2 * y := by
    have := Nat.mod_lt (x / 2) hy
    unfold trial
    rw [digit_toNat]
    omega
  apply (Nat.div_mod_unique hy).mpr
  by_cases h : trial x y < y
  · simpa [quotientBit, takeStep, hy, h] using And.intro he h
  · simp only [quotientBit, takeStep, hy, h, decide_true, decide_false, Bool.not_false,
      Bool.and_true, Bool.toNat_true, ite_true, wrapped, ite_false, mul_add, mul_one]
    omega

/-- Process the high digits first. The trial remainder is bounded by the
width of the processed dividend, so no additional bit is needed. The step
bit is masked when the divisor is zero. -/
def divAux {n : ℕ} {f : σ → ℕ} (x : Word Γ n f) (y : Word Γ w g)
    (b : Bit Γ (fun s => decide (0 < g s))) (hn : n ≤ w) :
    Block Γ (n * (3*w+1)) (fun Δ =>
      Word Δ n (fun s => f s / g s) × Word Δ n (fun s => f s % g s)) :=
  match n with
  | 0 => by
    have hz (s : σ) : f s = 0 := by have := x.bound s; omega
    exact Block.pure ⟨Word.empty Γ (fun s => by simp [hz]), Word.empty Γ (fun s => by simp [hz])⟩
  | k+1 => by
    let r := divAux (n := k) x.high y b (by omega)
    let t : Word _ (k+1) (fun s => trial (f s) (g s)) :=
      Word.cons (r.bit x.low) r.out.2 (fun _ => rfl)
    let d := diff (t.pad w hn) (r.word y)
    let a := gate (fun p q _ => takeStep p q) (d.bit (r.bit b)) d.out.1 d.out.1
    let m := mux a.out (a.word d.out.2) (a.word (d.word (t.pad w hn)))
    refine (r.follow (d.follow (a.follow (m.finish ?_)))).weaken ?_
    · let u := m.out.relabel (g := fun s => f s % g s)
        (fun s => (div_decomposition w (f s) (g s)).2.symm)
      exact ⟨Word.cons (m.bit a.out) (m.word (a.word (d.word r.out.1)))
        (fun s => (div_decomposition w (f s) (g s)).1),
        u.resize _ fun s => lt_of_le_of_lt (Nat.mod_le _ _) (x.bound s)⟩
    · rw [Nat.succ_mul k (3*w+1)]
      omega

def divMod (x : Word Γ w f) (y : Word Γ w g) :
    Block Γ (2*w + w * (3*w+1)) (fun Δ =>
      Word Δ w (fun s => f s / g s) × Word Δ w (fun s => f s % g s)) := by
  let a := lt (Word.zero Γ w) y
  exact a.follow (divAux (a.word x) (a.word y) a.out le_rfl)

/-! ### Compositional compiler and external input format -/

def finishWord (p : Block Γ k (fun Δ => Word Δ n f))
    (hw : n ≤ 2*w+2) (hc : k ≤ 5*(w+1)^2) :
    Block Γ (5*(w+1)^2) (fun Δ => Word Δ (2*w+2) f) :=
  (p.finish (Q := fun Δ => Word Δ (2*w+2) f) (p.out.pad _ hw)).weaken hc

def test (p : σ → Prop) [DecidablePred p]
    (a : Block Γ k (fun Δ => Bit Δ (fun s => decide (p s)))) :
    Block Γ k (fun Δ => Word Δ 1 (fun s => if p s then 1 else 0)) :=
  a.finish (a.out.word.relabel (fun _ => decide_nat _))

/-- The compiler works on any three available words and preserves older
wires through `Block.word`. No value of an operand is inspected. -/
def implement (o : Op) (x : Word Γ w f) (y : Word Γ w g) (z : Word Γ w h) :
    Block Γ (5*(w+1)^2) (fun Δ => Word Δ (2*w+2) (fun s => o.eval (f s) (g s) (h s))) :=
  match o with
  | .zero => Block.pure (Word.zero Γ _)
  | .one => Block.pure ((Bit.const Γ true).word.pad _ (by omega))
  | .copy => Block.pure (x.pad _ (by omega))
  | .add => finishWord (add x y) (by omega) (by nlinarith)
  | .sub => finishWord (sub x y) (by omega) (by nlinarith)
  | .mul => finishWord (mul x y le_rfl) (by omega) (by nlinarith)
  | .div => by
    let d := divMod x y
    exact finishWord (n := w) (d.finish d.out.1) (by omega) (by nlinarith)
  | .mod => by
    let d := divMod x y
    exact finishWord (n := w) (d.finish d.out.2) (by omega) (by nlinarith)
  | .eq => finishWord (test (fun s => f s = g s) (eq x y)) (by omega) (by nlinarith)
  | .lt => finishWord (test (fun s => f s < g s) (lt x y)) (by omega) (by nlinarith)
  | .le => finishWord (test (fun s => f s ≤ g s) (le x y)) (by omega) (by nlinarith)
  | .sel => finishWord (select x y z) (by omega) (by nlinarith)

/-- Obtain a word from a contiguous slice of the input. -/
def load {w : ℕ} {f : σ → ℕ} (start : ℕ) (hf : ∀ s, f s < 2 ^ w)
    (hi : ∀ s i, i < w → Γ s (start+i) = (f s).testBit i)
    (hs : ∀ s, start+w ≤ (Γ s).top) : Word Γ w f :=
  match w with
  | 0 => Word.empty Γ fun s => by have := hf s; omega
  | k+1 => by
    let b : Bit Γ (fun s => digit (f s)) :=
      ⟨.idx start, (fun s => by simpa [digit, Ref.eval] using hi s 0 (Nat.zero_lt_succ _)),
       fun s => by have := hs s; rw [Ref.fits]; omega⟩
    have hh (s : σ) : f s / 2 < 2^k := by
      have := hf s
      rw [pow_succ] at this
      omega
    have ht (s : σ) (i : ℕ) (h : i < k) : Γ s (start+1+i) = (f s / 2).testBit i := by
      rw [show start+1+i = start+(i+1) by omega, hi s _ (by omega), Nat.testBit_succ]
    exact Word.cons b (load (start+1) hh ht (fun s => by have := hs s; omega)) (fun s => by rw [digit_toNat]; omega)

end Binary

/-- Each of the three inputs occupies `w` wires, least significant bit
first, followed by zero padding. The first input starts at wire zero. -/
def input (w x y z : ℕ) : Mem :=
  ⟨3*w, fun i =>
    if i < w then x.testBit i
    else if i < 2*w then y.testBit (i-w)
    else if i < 3*w then z.testBit (i-2*w)
    else false⟩
namespace Binary

structure Args (w : ℕ) where
  x : Fin (2^w)
  y : Fin (2^w)
  z : Fin (2^w)

def init (w : ℕ) (s : Args w) := input w s.x s.y s.z

def program (o : Op) (w : ℕ) :
    Block (init w) (5*(w+1)^2)
      (fun Δ => Word Δ (2*w+2) (fun s => o.eval s.x s.y s.z)) := by
  let x : Word (init w) w (fun s => s.x.val) :=
    load 0 (fun s => s.x.isLt) (fun s i hi => by simp [init, input, hi])
      (fun _ => by change 0+w ≤ 3*w; omega)
  let y : Word (init w) w (fun s => s.y.val) :=
    load w (fun s => s.y.isLt) (fun s i hi => by
      simp [init, input, show ¬w+i < w by omega, show w+i < 2*w by omega])
      (fun _ => by change w+w ≤ 3*w; omega)
  let z : Word (init w) w (fun s => s.z.val) :=
    load (2*w) (fun s => s.z.isLt) (fun s i hi => by
      simp [init, input, show ¬2*w+i < w by omega, show ¬2*w+i < 2*w by omega,
        show 2*w+i < 3*w by omega])
      (fun _ => by change 2*w+w ≤ 3*w; omega)
  exact implement o x y z

end Binary

/-- A concrete circuit for each public opcode and width. -/
def compile (o : Op) (w : ℕ) : Circuit :=
  let p := Binary.program o w
  ⟨p.gates, p.out.refs⟩

theorem compile_length (o : Op) (w : ℕ) :
    (compile o w).gates.length ≤ 5*(w+1)^2 :=
  (Binary.program o w).bound

theorem compile_width (o : Op) (w : ℕ) :
    (compile o w).output.length = 2*w+2 :=
  (Binary.program o w).out.width

/-- The gate record and each output reference fit within the input
wires plus the gates generated so far. No unbounded address is used. -/
theorem compile_wired (o : Op) (w : ℕ) :
    Wired (3*w) (compile o w).gates ∧
    ∀ r ∈ (compile o w).output, r.fits (3*w + (compile o w).gates.length) := by
  let s : Binary.Args w := ⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩⟩
  let p := Binary.program o w
  refine ⟨p.wired s, fun r hr => ?_⟩
  have h := p.out.safe s r hr
  rw [Binary.after, runGates_top] at h
  exact h

theorem compile_eval (o : Op) (w x y z : ℕ) (hx : x < 2^w) (hy : y < 2^w) (hz : z < 2^w) :
    (compile o w).eval (input w x y z) = o.eval x y z :=
  (Binary.program o w).out.valid ⟨⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩⟩

/-- Every opcode is implemented on all binary inputs of width `w`,
without truncation of the result. This includes `w = 0`. -/
theorem arithmetic (o : Op) (w : ℕ) :
    (compile o w).gates.length ≤ gateBound w ∧
    (compile o w).output.length = 2*w+2 ∧
    ∀ x y z : ℕ, x < 2^w → y < 2^w → z < 2^w →
      (compile o w).eval (input w x y z) = o.eval x y z :=
  ⟨(compile_length o w).trans (Nat.mul_le_mul_right _ (by decide : 5 ≤ 256)),
   compile_width o w, compile_eval o w⟩

#print axioms arithmetic

namespace Binary

/-! ### Work of the width-dependent circuit generator

A visit constructs a block, joins two blocks, or selects its output.
It may traverse wiring lists. This count is kept separate from the
number of executed gates so that both can be charged. -/

variable {σ : Type} {Γ : σ → Mem} {f g h : σ → ℕ} {u : σ → Bool} {w n : ℕ}

theorem mux_visits (b : Bit Γ u) (x : Word Γ w f) (y : Word Γ w g) :
    (mux b x y).visits ≤ 4*w + 1 := by
  induction w generalizing Γ f g with
  | zero => rw [mux]; exact le_rfl
  | succ k ih =>
    rw [mux]
    let a := gate chooseBit b x.low y.low
    have := ih (a.bit b) (a.word x.high) (a.word y.high)
    change 1 + ((mux (w := k) (a.bit b) (a.word x.high) (a.word y.high)).visits + 1) + 1 + 1 ≤ _
    omega

theorem adder_visits (b : Bit Γ u) (x : Word Γ w f) (y : Word Γ w g) :
    (adder b x y).visits ≤ 6*w + 1 := by
  induction w generalizing Γ f g u with
  | zero => rw [adder]; exact le_rfl
  | succ k ih =>
    rw [adder]
    let a := gate addBit x.low y.low b
    let c := gate carry (a.bit x.low) (a.bit y.low) (a.bit b)
    have := ih c.out (c.word (a.word x.high)) (c.word (a.word y.high))
    let r := adder (w := k) c.out (c.word (a.word x.high)) (c.word (a.word y.high))
    change 1 + (1 + (r.visits + 1) + 1) + 1 + 1 ≤ _
    change r.visits ≤ _ at this
    omega

theorem subtractor_visits (b : Bit Γ u) (x : Word Γ w f) (y : Word Γ w g) :
    (subtractor b x y).visits ≤ 6*w + 1 := by
  induction w generalizing Γ f g u with
  | zero => rw [subtractor]; exact le_rfl
  | succ k ih =>
    rw [subtractor]
    let a := gate subBit x.low y.low b
    let c := gate borrow (a.bit x.low) (a.bit y.low) (a.bit b)
    have := ih c.out (c.word (a.word x.high)) (c.word (a.word y.high))
    let r := subtractor (w := k) c.out (c.word (a.word x.high)) (c.word (a.word y.high))
    change 1 + (1 + (r.visits + 1) + 1) + 1 + 1 ≤ _
    change r.visits ≤ _ at this
    omega

theorem add_visits (x : Word Γ w f) (y : Word Γ w g) : (add x y).visits ≤ 6*w+2 :=
  Nat.add_le_add_right (adder_visits (Bit.const Γ false) x y) _

theorem diff_visits (x : Word Γ w f) (y : Word Γ w g) : (diff x y).visits ≤ 6*w+2 :=
  Nat.add_le_add_right (subtractor_visits (Bit.const Γ false) x y) _

theorem lt_visits (x : Word Γ w f) (y : Word Γ w g) : (lt x y).visits ≤ 6*w+3 :=
  Nat.add_le_add_right (diff_visits x y) _

theorem le_visits (x : Word Γ w f) (y : Word Γ w g) : (le x y).visits ≤ 6*w+6 := by
  change (lt y x).visits + (1+1) + 1 ≤ _
  have := lt_visits y x
  omega

theorem eq_visits (x : Word Γ w f) (y : Word Γ w g) : (eq x y).visits ≤ 12*w+11 := by
  let a := lt x y
  let b := lt (a.word y) (a.word x)
  have ha : a.visits ≤ 6*w+3 := lt_visits _ _
  have hb : b.visits ≤ 6*w+3 := lt_visits _ _
  change a.visits + (b.visits + (1 + 1) + 1) + 1 + 1 ≤ _
  omega

theorem sub_visits (x : Word Γ w f) (y : Word Γ w g) : (sub x y).visits ≤ 10*w+6 := by
  let d := diff x y
  let m := mux d.out.1 (Word.zero _ w) d.out.2
  have hd : d.visits ≤ 6*w+2 := diff_visits _ _
  have hm : m.visits ≤ 4*w+1 := mux_visits _ _ _
  change d.visits + (m.visits + 1) + 1 + 1 ≤ _
  omega

theorem select_visits (x : Word Γ w f) (y : Word Γ w g) (z : Word Γ w h) :
    (select x y z).visits ≤ 10*w+7 := by
  let l := lt (Word.zero Γ w) x
  let m := mux l.out (l.word y) (l.word z)
  have hl : l.visits ≤ 6*w+3 := lt_visits _ _
  have hm : m.visits ≤ 4*w+1 := mux_visits _ _ _
  change l.visits + (m.visits + 1) + 1 + 1 ≤ _
  omega

theorem mul_visits (x : Word Γ n f) (y : Word Γ w g) (hn : n ≤ w) :
    (mul x y hn).visits ≤ n * (16*w+7) + 1 := by
  induction n generalizing f with
  | zero => rw [mul]; change 1 ≤ 0 * (16*w+7) + 1; simp
  | succ k ih =>
    rw [mul]
    let r := mul (n := k) x.high y (by omega)
    let a := mux (r.bit x.low) (r.word y) (Word.zero _ w)
    let sh : Word _ (w+k+1) (fun s => 2 * (f s / 2 * g s)) :=
      Word.cons (Bit.const _ false) (a.word r.out) fun _ => by simp
    let p := add sh (a.out.pad (w+k+1) (by omega))
    have hr : r.visits ≤ k * (16*w+7)+1 := ih x.high (by omega)
    have ha : a.visits ≤ 4*w+1 := mux_visits _ _ _
    have hp : p.visits ≤ 6*(w+k+1)+2 := add_visits _ _
    change r.visits + (a.visits + (p.visits + 1) + 1) + 1 + 1 ≤ _
    rw [Nat.succ_mul k (16*w+7)]
    omega

theorem divAux_visits (x : Word Γ n f) (y : Word Γ w g)
    (b : Bit Γ (fun s => decide (0 < g s))) (hn : n ≤ w) :
    (divAux x y b hn).visits ≤ n * (10*w+9) + 1 := by
  induction n generalizing f with
  | zero => rw [divAux]; change 1 ≤ 0 * (10*w+9) + 1; simp
  | succ k ih =>
    rw [divAux]
    let r := divAux (n := k) x.high y b (by omega)
    let t : Word _ (k+1) (fun s => trial (f s) (g s)) :=
      Word.cons (r.bit x.low) r.out.2 (fun _ => rfl)
    let d := diff (t.pad w hn) (r.word y)
    let a := gate (fun p q _ => takeStep p q) (d.bit (r.bit b)) d.out.1 d.out.1
    let m := mux a.out (a.word d.out.2) (a.word (d.word (t.pad w hn)))
    have hr : r.visits ≤ k * (10*w+9)+1 := ih x.high (by omega)
    have hd : d.visits ≤ 6*w+2 := diff_visits _ _
    have hm : m.visits ≤ 4*w+1 := mux_visits _ _ _
    change r.visits + (d.visits + (1 + (m.visits + 1) + 1) + 1) + 1 + 1 ≤ _
    rw [Nat.succ_mul k (10*w+9)]
    omega

theorem divMod_visits (x : Word Γ w f) (y : Word Γ w g) :
    (divMod x y).visits ≤ 6*w + 5 + w * (10*w+9) := by
  let a := lt (Word.zero Γ w) y
  let r := divAux (a.word x) (a.word y) a.out le_rfl
  have ha : a.visits ≤ 6*w+3 := lt_visits _ _
  have hr : r.visits ≤ w * (10*w+9)+1 := divAux_visits _ _ _ _
  change a.visits + r.visits + 1 ≤ _
  omega

theorem implement_visits (o : Op) (x : Word Γ w f) (y : Word Γ w g) (z : Word Γ w h) :
    (implement o x y z).visits ≤ 20 * (w+1)^2 := by
  cases o with
  | zero | one | copy => change 1 ≤ _; exact Nat.succ_le_of_lt (by positivity)
  | add =>
    change (add x y).visits + 1 + 1 ≤ _
    nlinarith [add_visits x y]
  | sub =>
    change (sub x y).visits + 1 + 1 ≤ _
    nlinarith [sub_visits x y]
  | mul =>
    change (mul x y le_rfl).visits + 1 + 1 ≤ _
    nlinarith [mul_visits x y le_rfl]
  | div | mod =>
    change (divMod x y).visits + 1 + 1 + 1 ≤ _
    nlinarith [divMod_visits x y]
  | eq =>
    change (eq x y).visits + 1 + 1 + 1 ≤ _
    nlinarith [eq_visits x y]
  | lt =>
    change (lt x y).visits + 1 + 1 + 1 ≤ _
    nlinarith [lt_visits x y]
  | le =>
    change (le x y).visits + 1 + 1 + 1 ≤ _
    nlinarith [le_visits x y]
  | sel =>
    change (select x y z).visits + 1 + 1 ≤ _
    nlinarith [select_visits x y z]

end Binary

theorem compile_visits (o : Op) (w : ℕ) :
    (Binary.program o w).visits ≤ 20*(w+1)^2 := by
  unfold Binary.program
  exact Binary.implement_visits _ _ _ _

#print axioms compile_wired
#print axioms compile_visits
end Bits
