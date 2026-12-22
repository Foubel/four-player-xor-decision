import Bits.Model
import Bits.Arithmetic

/-! A charged interpreter for `P`. Operands are references into an
append-only heap of immutable, tagged blocks. Values of type `D` index
the correctness proofs. They are never traversed by an instruction.

The only tree traversal occurs once when the external input is loaded.
The returned result is a reference. There is no implicit expansion of
a shared result into its possibly much larger tree representation.
-/
namespace Bits

mutual
  /-- Cells used by the initial tree, excluding the reserved zero block.
  A number occupies a tag and a payload. A pair has two references.
  An array has a length field and one reference per position. -/
  def inputCells : D → ℕ
    | .n _ => 2
    | .p x y => inputCells x + inputCells y + 3
    | .a xs => listCells xs + 2
  def listCells : List D → ℕ
    | [] => 0
    | x :: xs => inputCells x + 1 + listCells xs
end

/-- All numeric payloads fit the supplied word width. -/
def Small (w : ℕ) : D → Prop
  | .n x => x < 2 ^ w
  | .p x y => Small w x ∧ Small w y
  | .a xs => ∀ x ∈ xs, Small w x

theorem listCells_eq (xs : List D) :
    listCells xs = xs.length + (xs.map inputCells).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listCells, List.length_cons, List.map_cons, List.sum_cons, ih]; omega

theorem listCells_le (xs : List D) (b : ℕ) (h : ∀ x ∈ xs, inputCells x ≤ b) :
    listCells xs ≤ xs.length * (b+1) := by
  induction xs with
  | nil => simp [listCells]
  | cons x xs ih =>
    rw [listCells, List.length_cons, Nat.succ_mul]
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    omega

namespace RAM

/-- The semantics of a block under a naming map uses references,
never a traversal of the named subtrees. -/
inductive Cell where
  | num (n : ℕ)
  | pair (left right : ℕ)
  | array (items : List ℕ)

def Cell.size : Cell → ℕ
  | .num _ => 2
  | .pair _ _ => 3
  | .array xs => xs.length + 2

def Cell.good (w limit : ℕ) : Cell → Prop
  | .num n => n < 2^w
  | .pair a b => a < limit ∧ b < limit
  | .array xs => ∀ i ∈ xs, i < limit

def Cell.decode (d : ℕ → D) : Cell → D
  | .num n => .n n
  | .pair a b => .p (d a) (d b)
  | .array xs => .a (xs.map d)

variable {w n k l : ℕ}

theorem Cell.good_mono {c : Cell} (hc : c.good w n) (hn : n ≤ k) : c.good w k := by
  cases c with
  | num => exact hc
  | pair => exact ⟨lt_of_lt_of_le hc.1 hn, lt_of_lt_of_le hc.2 hn⟩
  | array => exact fun i h => lt_of_lt_of_le (hc i h) hn

theorem Cell.decode_congr {c : Cell} {d e : ℕ → D} (hc : c.good w n)
    (he : ∀ i < n, d i = e i) : c.decode d = c.decode e := by
  cases c with
  | num => rfl
  | pair a b => rw [decode, decode, he a hc.1, he b hc.2]
  | array xs =>
    rw [decode, decode, List.map_congr_left (f := d) (g := e) (fun i hi => he i (hc i hi))]

/-- A random-access store. `names` is a ghost naming map used only for
proofs. `next` is the next free address. Index zero is a permanent zero. -/
structure Heap (w : ℕ) where
  next : ℕ
  read : ℕ → Cell
  names : ℕ → D
  valid : ∀ i, (read i).good w next
  fits : ∀ i, (read i).size ≤ next
  sound : ∀ i, (read i).decode names = names i
  zero : read 0 = .num 0
  pos : 0 < next

def start (w : ℕ) : Heap w where
  next := 2
  read _ := .num 0
  names _ := .n 0
  valid _ := Nat.two_pow_pos _
  fits _ := le_rfl
  sound _ := rfl
  zero := rfl
  pos := by decide

variable {H J K : Heap w} {x y z : D} {xs ys : List D}

structure Ext (H J : Heap w) : Prop where
  more : H.next ≤ J.next
  read : ∀ i < H.next, J.read i = H.read i
  names : ∀ i < H.next, J.names i = H.names i

theorem Ext.refl (H : Heap w) : Ext H H := ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Ext.trans (a : Ext H J) (b : Ext J K) : Ext H K :=
  ⟨a.more.trans b.more,
   fun i hi => (b.read i (lt_of_lt_of_le hi a.more)).trans (a.read i hi),
   fun i hi => (b.names i (lt_of_lt_of_le hi a.more)).trans (a.names i hi)⟩

/-- The next block is written once. A pointer in the new block must
already be below the old frontier. -/
def push (H : Heap w) (c : Cell) (hc : c.good w H.next) : Heap w where
  next := H.next + c.size
  read i := if i = H.next then c else H.read i
  names i := if i = H.next then c.decode H.names else H.names i
  valid i := by
    split
    · exact Cell.good_mono hc (Nat.le_add_right _ _)
    · exact Cell.good_mono (H.valid _) (Nat.le_add_right _ _)
  fits i := by
    split
    · exact Nat.le_add_left _ _
    · exact (H.fits _).trans (Nat.le_add_right _ _)
  sound i := by
    have he (j : ℕ) (hj : j < H.next) :
        (if j = H.next then c.decode H.names else H.names j) = H.names j := ite_eq_right hj.ne
    split
    · exact Cell.decode_congr hc he
    · exact (Cell.decode_congr (H.valid i) he).trans (H.sound i)
  zero := by rw [ite_eq_right H.pos.ne, H.zero]
  pos := lt_of_lt_of_le H.pos (Nat.le_add_right _ _)

theorem push_ext (H : Heap w) (c : Cell) (hc : c.good w H.next) :
    Ext H (push H c hc) :=
  ⟨Nat.le_add_right _ _, fun _ hi => ite_eq_right hi.ne, fun _ hi => ite_eq_right hi.ne⟩

/-- A register contains a single address. -/
structure Ptr (H : Heap w) (x : D) where
  addr : ℕ
  range : addr < H.next
  spec : H.names addr = x

structure Refs (H : Heap w) (xs : List D) where
  ids : List ℕ
  range : ∀ i ∈ ids, i < H.next
  spec : ids.map H.names = xs

def Ptr.move (u : Ptr H x) (e : Ext H J) : Ptr J x :=
  ⟨u.addr, lt_of_lt_of_le u.range e.more, (e.names _ u.range).trans u.spec⟩

def Ptr.relabel (u : Ptr H x) (h : x = y) : Ptr H y :=
  ⟨u.addr, u.range, u.spec.trans h⟩

def Refs.move (u : Refs H xs) (e : Ext H J) : Refs J xs :=
  ⟨u.ids, fun i hi => lt_of_lt_of_le (u.range i hi) e.more,
    (List.map_congr_left (fun i hi => e.names i (u.range i hi))).trans u.spec⟩

def Refs.relabel (u : Refs H xs) (h : xs = ys) : Refs H ys :=
  ⟨u.ids, u.range, u.spec.trans h⟩

def Ptr.zero (H : Heap w) : Ptr H (.n 0) :=
  ⟨0, H.pos, by rw [← H.sound 0, H.zero]; rfl⟩

def Refs.nil (H : Heap w) : Refs H [] := ⟨[], by simp, rfl⟩

def Refs.cons (u : Ptr H x) (v : Refs H xs) : Refs H (x :: xs) :=
  ⟨u.addr :: v.ids, by
    simp only [List.mem_cons]
    rintro i (rfl | hi)
    · exact u.range
    · exact v.range i hi,
   by rw [List.map_cons, u.spec, v.spec]⟩

theorem Refs.length (a : Refs H xs) : a.ids.length = xs.length := by
  simpa only [List.length_map] using congrArg List.length a.spec

def Refs.take (a : Refs H xs) (n : ℕ) : Refs H (xs.take n) :=
  ⟨a.ids.take n, fun i hi => a.range i (List.mem_of_mem_take hi),
   by rw [List.map_take, a.spec]⟩

def Refs.append (a : Refs H xs) (b : Refs H ys) : Refs H (xs ++ ys) :=
  ⟨a.ids ++ b.ids, by
    simp only [List.mem_append]
    exact fun i hi => hi.elim (a.range i) (b.range i),
   by rw [List.map_append, a.spec, b.spec]⟩

def Cell.value : Cell → ℕ
  | .num x => x
  | _ => 0
def Cell.left : Cell → ℕ
  | .pair a _ => a
  | _ => 0
def Cell.right : Cell → ℕ
  | .pair _ b => b
  | _ => 0
def Cell.items : Cell → List ℕ
  | .array xs => xs
  | _ => []

theorem Ptr.den (a : Ptr H x) : (H.read a.addr).decode H.names = x :=
  (H.sound _).trans a.spec

def Ptr.num (a : Ptr H x) : ℕ := (H.read a.addr).value

theorem Ptr.num_spec (a : Ptr H x) : a.num = x.num := by
  have he := congrArg D.num a.den
  unfold Ptr.num
  cases h : H.read a.addr <;> rw [h] at he <;> exact he

theorem Ptr.num_lt (a : Ptr H x) : a.num < 2 ^ w := by
  have he := H.valid a.addr
  unfold Ptr.num
  cases h : H.read a.addr <;> rw [h] at he
  · exact he
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem Heap.zero_name (H : Heap w) : H.names 0 = .n 0 := (Ptr.zero H).spec

def Ptr.fst (a : Ptr H x) : Ptr H x.fst := by
  refine ⟨(H.read a.addr).left, ?_, ?_⟩
  · have he := H.valid a.addr
    cases heq : H.read a.addr <;> rw [heq] at he
    · exact H.pos
    · exact he.1
    · exact H.pos
  · have he := congrArg D.fst a.den
    cases heq : H.read a.addr <;> rw [heq] at he <;>
      simpa only [Cell.left, Cell.decode, D.fst, Heap.zero_name] using he

def Ptr.snd (a : Ptr H x) : Ptr H x.snd := by
  refine ⟨(H.read a.addr).right, ?_, ?_⟩
  · have he := H.valid a.addr
    cases heq : H.read a.addr <;> rw [heq] at he
    · exact H.pos
    · exact he.2
    · exact H.pos
  · have he := congrArg D.snd a.den
    cases heq : H.read a.addr <;> rw [heq] at he <;>
      simpa only [Cell.right, Cell.decode, D.snd, Heap.zero_name] using he

theorem items_range (H : Heap w) (a i : ℕ) (hi : i ∈ (H.read a).items) : i < H.next := by
  have he := H.valid a
  cases h : H.read a <;> rw [h] at hi he
  · simp [Cell.items] at hi
  · simp [Cell.items] at hi
  · exact he i hi

theorem items_spec (H : Heap w) (a : ℕ) :
    (H.read a).items.map H.names = (H.names a).arr := by
  rw [← H.sound a]
  cases H.read a <;> rfl

def Ptr.arr (a : Ptr H x) : Refs H x.arr :=
  ⟨(H.read a.addr).items, items_range H _, by rw [items_spec, a.spec]⟩

def Refs.get (a : Refs H xs) (i : ℕ) : Ptr H (xs[i]?.getD (.n 0)) := by
  refine ⟨a.ids[i]?.getD 0, ?_, ?_⟩
  · cases h : a.ids[i]? with
    | none => exact H.pos
    | some j => exact a.range j (List.mem_of_getElem? h)
  · have he := congrArg (fun ys => (ys : List D)[i]?) a.spec
    simp only [List.getElem?_map] at he
    rw [← he]
    cases a.ids[i]? with
    | none => exact Heap.zero_name _
    | some => rfl

def Refs.flatten (a : Refs H xs) (w' : ℕ) :
    Refs H (xs.flatMap fun y => y.arr.take w') := by
  refine ⟨a.ids.flatMap (fun i => (H.read i).items.take w'), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hj
    exact items_range H i j (List.mem_of_mem_take hi)
  · calc
      _ = (a.ids.map H.names).flatMap (fun y => y.arr.take w') := by
        simp only [List.map_flatMap, List.flatMap_map, List.map_take, items_spec]
      _ = _ := by rw [a.spec]

theorem flatten_bound (xs : List D) (w : ℕ) :
    (xs.flatMap fun y => y.arr.take w).length ≤ xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_take, List.length_cons, Nat.succ_mul]
    omega

/-! ### Charged blocks and allocation -/

/-- The fixed tariff at each visited node covers the dispatch, stack,
header reads, register moves, bounds checks, array scans and counters.
Even flattening visits at most `w` rows of at most `w` references each.
Allocations, gate evaluations and loop bodies are charged separately. -/
def dispatch (w : ℕ) := 128 * (w+1)^2

/-- The physical storage has no denotation map. -/
structure Raw where
  next : ℕ
  read : ℕ → Cell

def Heap.raw (H : Heap w) : Raw := ⟨H.next, H.read⟩

/-- A trace records every dispatched instruction, loop iteration,
scalar gate count, and immutable block write. -/
inductive Event where
  | visit
  | cycle (moves : ℕ)
  | gates (op : Op) (count : ℕ)
  | write (block : Cell)

def Event.units (w : ℕ) : Event → ℕ
  | .visit => dispatch w
  | .cycle m => m
  | .gates _ n => n
  | .write c => c.size

def Event.cells : Event → ℕ
  | .write c => c.size
  | _ => 0

def Event.apply (r : Raw) : Event → Raw
  | .write c => ⟨r.next+c.size, fun i => if i = r.next then c else r.read i⟩
  | _ => r

/-- A gate charge must be the exact compiled size for that width.
At each write all references must precede the new block. -/
inductive Trace (w : ℕ) : Heap w → Heap w → ℕ → List Event → Prop
  | empty (H : Heap w) : Trace w H H 0 []
  | write (H : Heap w) (c : Cell) (hc : c.good w H.next) :
      Trace w H (push H c hc) c.size [.write c]
  | visit (H : Heap w) : Trace w H H (dispatch w) [.visit]
  | gates (H : Heap w) (o : Op) (count : ℕ) (he : count = (compile o w).gates.length) :
      Trace w H H count [.gates o count]
  | cycle (H : Heap w) (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 32) : Trace w H H m [.cycle m]
  | append {H J K : Heap w} {n m : ℕ} {xs ys : List Event} :
      Trace w H J n xs → Trace w J K m ys → Trace w H K (n+m) (xs ++ ys)

theorem Trace.receipt {es : List Event} (a : Trace w H J n es) :
    (es.map (Event.units w)).sum = n ∧
    H.next + (es.map Event.cells).sum = J.next ∧
    es.foldl Event.apply H.raw = J.raw := by
  induction a with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | write => exact ⟨rfl, rfl, rfl⟩
  | visit => exact ⟨rfl, rfl, rfl⟩
  | gates => exact ⟨rfl, rfl, rfl⟩
  | cycle => exact ⟨rfl, rfl, rfl⟩
  | append _ _ ih jh =>
    simp only [List.map_append, List.sum_append, List.foldl_append, ih.1, jh.1,
      ← Nat.add_assoc, ih.2.1, jh.2.1, ih.2.2, jh.2.2, and_self]

def Ordered (H : Heap w) : Prop := ∀ i, (H.read i).good w i

theorem Trace.ordered {es : List Event} (a : Trace w H J n es) :
    Ordered H → Ordered J := by
  induction a with
  | empty | visit | gates | cycle => exact id
  | write H c hc =>
    intro h i
    change (if i = H.next then c else H.read i).good w i
    split
    · subst i; exact hc
    · exact h i
  | append _ _ ih jh => exact jh ∘ ih

/-- Mathematical interpretation of a pointer in raw memory. This operation
is not part of execution. A numeric answer is read with one projection. -/
def denote (read : ℕ → Cell) : ℕ → ℕ → D
  | 0, _ => .n 0
  | k+1, i => (read i).decode (denote read k)

theorem Ordered.denote_eq (h : Ordered H) (k i : ℕ) (hi : i < k) :
    denote H.read k i = H.names i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [denote]
    exact (Cell.decode_congr (h i) (fun j hj => ih j (by omega))).trans (H.sound i)

/-- `work` is charged in memory transactions and bounded local operations.
Every allocated cell is covered by work, including temporary environments.
`cap` is a static upper bound. -/
structure Run (H : Heap w) (cap : ℕ) (Q : Heap w → Type) where
  heap : Heap w
  ext : Ext H heap
  work : ℕ
  bound : work ≤ cap
  storage : heap.next ≤ H.next + work
  out : Q heap
  events : List Event
  trace : Trace w H heap work events

variable {Q R : Heap w → Type}

def Run.pure (a : Q H) : Run H 0 Q :=
  ⟨H, Ext.refl H, 0, le_rfl, le_rfl, a, [], .empty H⟩

def Run.tick (a : Run H n Q) (t : ℕ) (ev : Event) (ht : Trace w H H t [ev]) :
    Run H (n+t) Q :=
  ⟨a.heap, a.ext, a.work+t, Nat.add_le_add_right a.bound _,
    a.storage.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _), a.out, ev :: a.events,
    by rw [Nat.add_comm]; exact ht.append a.trace⟩

def Run.weaken (a : Run H n Q) (hn : n ≤ k) : Run H k Q :=
  ⟨a.heap, a.ext, a.work, a.bound.trans hn, a.storage, a.out, a.events, a.trace⟩

def Run.finish (a : Run H n Q) (b : R a.heap) : Run H n R :=
  ⟨a.heap, a.ext, a.work, a.bound, a.storage, b, a.events, a.trace⟩

def Run.follow (a : Run H n Q) (b : Run a.heap k R) : Run H (n+k) R :=
  ⟨b.heap, a.ext.trans b.ext, a.work + b.work, Nat.add_le_add a.bound b.bound,
   by rw [← Nat.add_assoc]; exact b.storage.trans (Nat.add_le_add_right a.storage _), b.out,
   a.events ++ b.events, a.trace.append b.trace⟩

def Run.keep (a : Run H n Q) (u : Ptr H x) : Ptr a.heap x := u.move a.ext

def alloc (H : Heap w) (c : Cell) (hc : c.good w H.next) :
    Run H c.size (fun J => Ptr J (c.decode H.names)) :=
  ⟨push H c hc, push_ext H c hc, c.size, le_rfl, le_rfl,
   ⟨H.next, Nat.lt_add_of_pos_right (by cases c <;> simp [Cell.size]), by simp [push]⟩,
   [.write c], .write H c hc⟩

def number (H : Heap w) (x : ℕ) (hx : x < 2^w) :
    Run H 2 (fun J => Ptr J (.n x)) := alloc H (.num x) hx

def pair (a : Ptr H x) (b : Ptr H y) : Run H 3 (fun J => Ptr J (.p x y)) := by
  let r := alloc H (.pair a.addr b.addr) ⟨a.range, b.range⟩
  exact r.finish (r.out.relabel (by rw [Cell.decode, a.spec, b.spec]))

def array (a : Refs H xs) : Run H (xs.length + 2) (fun J => Ptr J (.a xs)) := by
  let r := alloc H (.array a.ids) a.range
  refine (r.finish ?_).weaken ?_
  · exact r.out.relabel (by rw [Cell.decode, a.spec])
  · rw [Cell.size, a.length]

mutual
  /-- The only recursive traversal of the external tree. -/
  def load (H : Heap w) (x : D) (hx : Small w x) :
      Run H (inputCells x) (fun J => Ptr J x) :=
    match x with
    | .n i => by
      rw [Small] at hx
      exact (number H i hx).weaken (by rw [inputCells])
    | .p u v => by
      rw [Small] at hx
      let a := load H u hx.1
      let b := load a.heap v hx.2
      let c := pair (b.keep a.out) b.out
      exact (a.follow (b.follow c)).weaken (by rw [inputCells]; omega)
    | .a xs => by
      rw [Small] at hx
      let a := loadList H xs hx
      exact (a.follow (array a.out)).weaken (by rw [inputCells, listCells_eq]; omega)
  def loadList (H : Heap w) (xs : List D) (hx : ∀ x ∈ xs, Small w x) :
      Run H (xs.map inputCells).sum (fun J => Refs J xs) :=
    match xs with
    | [] => Run.pure (Refs.nil H)
    | x :: xs => by
      let a := load H x (hx _ (by simp))
      let b := loadList a.heap xs (fun y hy => hx _ (by simp [hy]))
      exact (a.follow (b.finish (Refs.cons (b.keep a.out) b.out))).weaken (by simp)
end

/-! ### A width-dependent library generated once from fixed code -/

/-- Materialize all twelve circuits once before executing the program.
Only a selection from this table happens inside a scalar instruction. -/
def table {α : Type} (make : Op → α) : Op → α :=
  let v0 := make .zero
  let v1 := make .one
  let vx := make .copy
  let va := make .add
  let vs := make .sub
  let vm := make .mul
  let vd := make .div
  let vr := make .mod
  let ve := make .eq
  let vt := make .lt
  let vl := make .le
  let vv := make .sel
  fun
  | .zero => v0
  | .one => v1
  | .copy => vx
  | .add => va
  | .sub => vs
  | .mul => vm
  | .div => vd
  | .mod => vr
  | .eq => ve
  | .lt => vt
  | .le => vl
  | .sel => vv

def opcodes : List Op :=
  [.zero, .one, .copy, .add, .sub, .mul, .div, .mod, .eq, .lt, .le, .sel]

theorem opcodes_all (o : Op) : o ∈ opcodes := by cases o <;> decide

structure Library (w : ℕ) where
  entry : Op → Circuit × ℕ
  net : ∀ o, (entry o).1 = compile o w
  generation : ∀ o, (entry o).2 = (Binary.program o w).visits

def prepare (w : ℕ) : Library w where
  entry := table fun o =>
    let p := Binary.program o w
    (⟨p.gates, p.out.refs⟩, p.visits)
  net o := by cases o <;> rfl
  generation o := by cases o <;> rfl

theorem Library.wiring (lib : Library w) (o : Op) :
    let c := (lib.entry o).1
    Wired (3*w) c.gates ∧ (∀ r ∈ c.output, r.fits (3*w + c.gates.length)) ∧
    c.gates.length ≤ 5*(w+1)^2 ∧ c.output.length = 2*w+2 := by
  rw [lib.net]
  exact ⟨(compile_wired o w).1, (compile_wired o w).2, compile_length o w, compile_width o w⟩

/-- Scalar values are computed by the compiled Boolean gates, with
zero extension on input and truncation to the low `w` result bits. -/
def scalar (lib : Library w) (o : Op) (a : Ptr H x) (b : Ptr H y) (c : Ptr H z) :
    Run H (2 + gateBound w) (fun J => Ptr J (machine w o x y z)) := by
  let net := (lib.entry o).1
  let value := net.eval (input w a.num b.num c.num)
  let r := number H (value % 2^w) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have he : D.n (value % 2^w) = machine w o x y z := by
    have hu := compile_eval o w a.num b.num c.num a.num_lt b.num_lt c.num_lt
    change D.n ((lib.entry o).1.eval (input w a.num b.num c.num) % 2^w) = _
    rw [lib.net, hu]
    simp only [machine, digit, ← a.num_spec, ← b.num_spec, ← c.num_spec,
      Nat.mod_eq_of_lt a.num_lt, Nat.mod_eq_of_lt b.num_lt, Nat.mod_eq_of_lt c.num_lt]
  refine ((r.finish (R := fun J => Ptr J (machine w o x y z))
      (r.out.relabel he)).tick net.gates.length (.gates o net.gates.length)
      (.gates H o _ (by unfold net; rw [lib.net]))).weaken ?_
  exact Nat.add_le_add_left (by unfold net; rw [lib.net]; exact (arithmetic o w).1) _

theorem width_lt (w : ℕ) : w < 2 ^ w := Nat.lt_two_pow_self

/-- Array construction and iteration only use counters below `w`. -/
def counters (H : Heap w) (ks : List ℕ) (hk : ∀ k ∈ ks, k < w) :
    Run H (ks.length * 2) (fun J => Refs J (ks.map D.n)) :=
  match ks with
  | [] => Run.pure (Refs.nil H)
  | k :: ks => by
    let a := number H k (lt_trans (hk _ (by simp)) (width_lt _))
    let b := counters a.heap ks (fun j hj => hk _ (by simp [hj]))
    exact (a.follow (b.finish (Refs.cons (b.keep a.out) b.out))).weaken
      (by rw [List.length_cons]; omega)

/-! ### Bounded control flow over references -/

structure Program (w cap : ℕ) (f : D → D) where
  run : ∀ {H : Heap w} {x : D}, Ptr H x → Run H cap (fun J => Ptr J (f x))

variable {f g h : D → D}

def mapCore (b : Program w n f) {H : Heap w} (env : Ptr H x)
    (ids : List ℕ) (hi : ∀ i ∈ ids, i < H.next) :
    Run H (ids.length * (n+32))
      (fun J => Refs J ((ids.map H.names).map fun y => f (.p x y))) :=
  match ids with
  | [] => (Run.pure (Refs.nil H)).weaken (Nat.zero_le _)
  | i :: is => by
    let a := pair env (⟨i, hi i (by simp), rfl⟩ : Ptr H (H.names i))
    let r := a.follow (b.run a.out)
    have hv (j : ℕ) (hj : j ∈ is) : j < H.next := hi j (by simp [hj])
    let m := mapCore b (r.keep env) is (fun j hj => lt_of_lt_of_le (hv j hj) r.ext.more)
    have he : is.map r.heap.names = is.map H.names :=
      List.map_congr_left (fun j hj => r.ext.names j (hv j hj))
    let v := Refs.cons (m.keep r.out) m.out
    refine ((r.follow (m.finish (v.relabel ?_))).tick 29 (.cycle 29)
      (.cycle _ 29 (by decide))).weaken ?_
    · simp only [List.map_cons, he]
    · rw [List.length_cons, Nat.succ_mul]
      omega

def mapLoop (b : Program w n f) (env : Ptr H x) (src : Refs H xs) (hs : xs.length ≤ w) :
    Run H (w * (n+32)) (fun J => Refs J (xs.map fun y => f (.p x y))) := by
  let m := mapCore b env src.ids src.range
  refine (m.finish (m.out.relabel ?_)).weaken ?_
  · rw [src.spec]
  · rw [src.length]
    exact Nat.mul_le_mul_right _ hs

def foldCore (b : Program w n f) {H : Heap w} {z : D} (env : Ptr H x) (acc : Ptr H z)
    (ids : List ℕ) (hi : ∀ i ∈ ids, i < H.next) :
    Run H (ids.length * (n+32))
      (fun J => Ptr J ((ids.map H.names).foldl (fun u y => f (.p x (.p u y))) z)) :=
  match ids with
  | [] => (Run.pure acc).weaken (Nat.zero_le _)
  | i :: is => by
    let a := pair acc (⟨i, hi i (by simp), rfl⟩ : Ptr H (H.names i))
    let p := pair (a.keep env) a.out
    let r := a.follow (p.follow (b.run p.out))
    have hv (j : ℕ) (hj : j ∈ is) : j < H.next := hi j (by simp [hj])
    let m := foldCore b (r.keep env) r.out is (fun j hj => lt_of_lt_of_le (hv j hj) r.ext.more)
    have he : is.map r.heap.names = is.map H.names :=
      List.map_congr_left (fun j hj => r.ext.names j (hv j hj))
    refine ((r.follow (m.finish (m.out.relabel ?_))).tick 26 (.cycle 26)
      (.cycle _ 26 (by decide))).weaken ?_
    · simp only [List.map_cons, List.foldl_cons, he]
    · rw [List.length_cons, Nat.succ_mul]
      omega

def foldLoop (b : Program w n f) (env : Ptr H x) (acc : Ptr H z)
    (src : Refs H xs) (hs : xs.length ≤ w) :
    Run H (w * (n+32)) (fun J => Ptr J (xs.foldl (fun u y => f (.p x (.p u y))) z)) := by
  let m := foldCore b env acc src.ids src.range
  refine (m.finish (m.out.relabel ?_)).weaken ?_
  · rw [src.spec]
  · rw [src.length]
    exact Nat.mul_le_mul_right _ hs

def iterCore (b : Program w n f) {H : Heap w} {z : D} (env : Ptr H x) (acc : Ptr H z)
    (k : ℕ) : Run H (k * (n+32)) (fun J => Ptr J ((fun u => f (.p x u))^[k] z)) :=
  match k with
  | 0 => (Run.pure acc).weaken (Nat.zero_le _)
  | k+1 => by
    let p := pair env acc
    let r := p.follow (b.run p.out)
    let m := iterCore b (r.keep env) r.out k
    refine ((r.follow (m.finish (m.out.relabel ?_))).tick 29 (.cycle 29)
      (.cycle _ 29 (by decide))).weaken ?_
    · rw [Function.iterate_succ_apply]
    · rw [Nat.succ_mul]
      omega

/-! ### A syntax-dependent bound -/

/-- A common traversal for the work bound and the polynomial degree.
The last argument is the slot for the body of a loop. -/
def measure (step : ℕ → ℕ → ℕ → ℕ) : P → ℕ
  | .var | .zero | .one => step 0 0 0
  | .left x | .right x | .len x | .single x | .flat x =>
    step (measure step x) 0 0
  | .pair x y | .idx x y | .cat x y | .share x y | .comp x y =>
    step (measure step x) (measure step y) 0
  | .tab x y | .map x y => step (measure step x) 0 (measure step y)
  | .calc _ x y z | .fold x y z | .iter x y z | .choose x y z =>
    step (measure step x) (measure step y) (measure step z)


def stepCap (w a b c : ℕ) := 512 * (w+1)^2 + a + b + w * (c+32)

def stepDegree (a b c : ℕ) := max a (max b c) + 6

def cap (w : ℕ) (p : P) := measure (stepCap w) p

def rank (p : P) := measure stepDegree p

theorem step_bound (hw : 8 ≤ w) {a b c d e f : ℕ}
    (ha : a ≤ (w+2)^d) (hb : b ≤ (w+2)^e) (hc : c ≤ (w+2)^f) :
    stepCap w a b c ≤ (w+2)^stepDegree d e f := by
  let m := max d (max e f)
  let X := (w+2)^m
  have hp : 0 < w + 2 := by omega
  have hX : 0 < X := Nat.pow_pos hp
  have ha' : a ≤ X := ha.trans (Nat.pow_le_pow_right hp (by unfold m; omega))
  have hb' : b ≤ X := hb.trans (Nat.pow_le_pow_right hp (by unfold m; omega))
  have hc' : c ≤ X := hc.trans (Nat.pow_le_pow_right hp (by unfold m; omega))
  have ht : 512 * (w+1)^2 + 2 + 33*w ≤ (w+2)^6 := by
    calc
      _ ≤ 1024 * (w+2)^2 := by nlinarith
      _ ≤ (w+2)^4 * (w+2)^2 := by
        apply Nat.mul_le_mul_right
        exact (by decide : 1024 ≤ 6^4).trans (Nat.pow_le_pow_left (by omega) _)
      _ = _ := (pow_add _ 4 2).symm
  calc
    _ ≤ X * (512 * (w+1)^2 + 2 + 33*w) := by
      unfold stepCap
      have h := Nat.mul_le_mul_right (512 * (w+1)^2) (show 1 ≤ X from hX)
      nlinarith
    _ ≤ X * (w+2)^6 := Nat.mul_le_mul_left X ht
    _ = _ := (pow_add _ m 6).symm

theorem cap_bound (hw : 8 ≤ w) (p : P) : cap w p ≤ (w+2)^rank p := by
  unfold cap rank
  induction p <;> simp only [measure] <;> apply step_bound hw <;>
    first | assumption | exact Nat.zero_le _

def Run.instr (r : Run H n Q) (hc : n + dispatch w ≤ k) : Run H k Q :=
  (r.tick (dispatch w) .visit (.visit H)).weaken hc

/-! ### One implementation for every instruction -/

namespace Program

def var (w : ℕ) : Program w (stepCap w 0 0 0) id :=
  ⟨fun a => (Run.pure a).instr (by simp only [dispatch, stepCap]; nlinarith)⟩

def zero (w : ℕ) : Program w (stepCap w 0 0 0) (fun _ => .n 0) :=
  ⟨fun {H} {_} _ => (Run.pure (Ptr.zero H)).instr (by simp only [dispatch, stepCap]; nlinarith)⟩

def one (hw : 8 ≤ w) : Program w (stepCap w 0 0 0) (fun _ => .n 1) :=
  ⟨fun {H} {_} _ => (number H 1 (by have := width_lt w; omega)).instr
    (by simp only [dispatch, stepCap]; nlinarith)⟩

def mkPair (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n k 0) (fun x => .p (f x) (g x)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let s := b.run (r.keep env)
  exact (r.follow (s.follow (pair (s.keep r.out) s.out))).instr
    (by simp only [dispatch, stepCap]; nlinarith)

def left (a : Program w n f) :
    Program w (stepCap w n 0 0) (fun x => (f x).fst) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  exact (r.finish r.out.fst).instr (by simp only [dispatch, stepCap]; nlinarith)

def right (a : Program w n f) :
    Program w (stepCap w n 0 0) (fun x => (f x).snd) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  exact (r.finish r.out.snd).instr (by simp only [dispatch, stepCap]; nlinarith)

def compute (hw : 8 ≤ w) (lib : Library w) (o : Op) (a : Program w n f) (b : Program w k g) (c : Program w l h) :
    Program w (stepCap w n k l) (fun x => machine w o (f x) (g x) (h x)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let s := b.run (r.keep env)
  let t := c.run (s.keep (r.keep env))
  let v := scalar lib o (t.keep (s.keep r.out)) (t.keep s.out) t.out
  exact (r.follow (s.follow (t.follow v))).instr
    (by simp only [dispatch, stepCap, gateBound]; nlinarith)

def idx (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n k 0) (fun x => ((f x).arr[min (g x).num w]?).getD (.n 0)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let s := b.run (r.keep env)
  let v := (s.keep r.out).arr.get (min s.out.num w)
  exact (r.follow (s.finish (v.relabel (by rw [s.out.num_spec])))).instr
    (by simp only [dispatch, stepCap]; nlinarith)

def len (a : Program w n f) :
    Program w (stepCap w n 0 0) (fun x => .n (min (f x).arr.length w)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let l := number r.heap (min r.out.arr.ids.length w) (lt_of_le_of_lt (min_le_right _ _) (width_lt w))
  exact (r.follow (l.finish (l.out.relabel (by rw [r.out.arr.length])))).instr
    (by simp only [dispatch, stepCap]; nlinarith)

def single (a : Program w n f) :
    Program w (stepCap w n 0 0) (fun x => .a [f x]) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  exact (r.follow (array (Refs.cons r.out (Refs.nil _)))).instr
    (by simp only [dispatch, stepCap, List.length_cons, List.length_nil]; nlinarith)

def cat (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n k 0) (fun x => .a (((f x).arr.take w) ++ ((g x).arr.take w))) := by
  refine ⟨fun {_} {x} env => ?_⟩
  let r := a.run env
  let s := b.run (r.keep env)
  let v := ((s.keep r.out).arr.take w).append (s.out.arr.take w)
  refine (r.follow (s.follow (array v))).instr ?_
  simp only [dispatch, stepCap, List.length_append, List.length_take]
  have h (x : ℕ) := min_le_left w x
  nlinarith [h (f x).arr.length, h (g x).arr.length]

def flat (a : Program w n f) :
    Program w (stepCap w n 0 0)
      (fun x => .a (((f x).arr.take w).flatMap fun y => y.arr.take w)) := by
  refine ⟨fun {_} {x} env => ?_⟩
  let r := a.run env
  let v := (r.out.arr.take w).flatten w
  refine (r.follow (array v)).instr ?_
  have h := (flatten_bound ((f x).arr.take w) w).trans
    (Nat.mul_le_mul_right w (List.length_take_le _ _))
  simp only [dispatch, stepCap]
  nlinarith

def share (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n k 0) (fun x => g (.p x (f x))) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let s := pair (r.keep env) r.out
  exact (r.follow (s.follow (b.run s.out))).instr
    (by simp only [dispatch, stepCap]; nlinarith)

def comp (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n k 0) (fun x => g (f x)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  exact (r.follow (b.run r.out)).instr (by simp only [dispatch, stepCap]; nlinarith)

def choose (hw : 8 ≤ w) (a : Program w n f) (b : Program w k g) (c : Program w l h) :
    Program w (stepCap w n k l) (fun x => if (f x).num = 0 then g x else h x) := by
  refine ⟨fun {_} {x} env => ?_⟩
  let r := a.run env
  if he : r.out.num = 0 then
    let s := b.run (r.keep env)
    have hz : (f x).num = 0 := r.out.num_spec.symm.trans he
    exact (r.follow (s.finish (s.out.relabel (by rw [ite_eq_left hz])))).instr
      (by simp only [dispatch, stepCap]; nlinarith)
  else
    let s := c.run (r.keep env)
    have hz : (f x).num ≠ 0 := fun h => he (r.out.num_spec.trans h)
    exact (r.follow (s.finish (s.out.relabel (by rw [ite_eq_right hz])))).instr
      (by simp only [dispatch, stepCap]; nlinarith)

def map (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n 0 k) (fun x => .a (((f x).arr.take w).map fun y => g (.p x y))) := by
  refine ⟨fun {_} {x} env => ?_⟩
  let r := a.run env
  let m := mapLoop b (r.keep env) (r.out.arr.take w) (List.length_take_le _ _)
  refine (r.follow (m.follow (array m.out))).instr ?_
  simp only [dispatch, stepCap, List.length_map, List.length_take]
  nlinarith [min_le_left w (f x).arr.length]

def fold (a : Program w n f) (b : Program w k g) (c : Program w l h) :
    Program w (stepCap w n k l)
      (fun x => ((f x).arr.take w).foldl (fun u y => h (.p x (.p u y))) (g x)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let s := b.run (r.keep env)
  let m := foldLoop c (s.keep (r.keep env)) s.out ((s.keep r.out).arr.take w)
    (List.length_take_le _ _)
  exact (r.follow (s.follow m)).instr (by simp only [dispatch, stepCap]; nlinarith)

def iter (a : Program w n f) (b : Program w k g) (c : Program w l h) :
    Program w (stepCap w n k l)
      (fun x => (fun u => h (.p x u))^[min (f x).num w] (g x)) := by
  refine ⟨fun env => ?_⟩
  let r := a.run env
  let s := b.run (r.keep env)
  let m := iterCore c (s.keep (r.keep env)) s.out (min r.out.num w)
  refine (r.follow (s.follow (m.finish (m.out.relabel ?_)))).instr ?_
  · rw [r.out.num_spec]
  · have := Nat.mul_le_mul_right (l+32) (min_le_right r.out.num w)
    simp only [dispatch, stepCap]
    omega

def tab (a : Program w n f) (b : Program w k g) :
    Program w (stepCap w n 0 k)
      (fun x => .a (List.ofFn fun i : Fin (min (f x).num w) => g (.p x (.n i.val)))) := by
  refine ⟨fun {_} {x} env => ?_⟩
  let r := a.run env
  let m := min r.out.num w
  have hm : m ≤ w := min_le_right _ _
  let ids := List.ofFn fun i : Fin m => i.val
  have hlen : ids.length = m := List.length_ofFn
  have hv : ∀ j ∈ ids, j < w := by
    intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact lt_of_lt_of_le i.isLt hm
  let nums := counters r.heap ids hv
  let q := mapLoop b (nums.keep (r.keep env)) nums.out (by rw [List.length_map, hlen]; exact hm)
  let v := array q.out
  refine (r.follow (nums.follow (q.follow (v.finish (v.out.relabel ?_))))).instr ?_
  · rw [← r.out.num_spec]
    simp only [ids, List.map_ofFn, Function.comp_def, m]
  · simp only [dispatch, stepCap, List.length_map, hlen]
    nlinarith

end Program

/-- Compilation by structural recursion on the single fixed program.
No loop count or operand value enters this compilation. -/
def usingLibrary (hw : 8 ≤ w) (lib : Library w) : (p : P) → Program w (cap w p) (p.run w)
  | .var => Program.var w
  | .zero => Program.zero w
  | .one => Program.one hw
  | .pair a b => Program.mkPair (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .left a => Program.left (usingLibrary hw lib a)
  | .right a => Program.right (usingLibrary hw lib a)
  | .calc o a b c => Program.compute hw lib o (usingLibrary hw lib a) (usingLibrary hw lib b) (usingLibrary hw lib c)
  | .idx a b => Program.idx (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .len a => Program.len (usingLibrary hw lib a)
  | .tab a b => Program.tab (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .map a b => Program.map (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .fold a b c => Program.fold (usingLibrary hw lib a) (usingLibrary hw lib b) (usingLibrary hw lib c)
  | .iter a b c => Program.iter (usingLibrary hw lib a) (usingLibrary hw lib b) (usingLibrary hw lib c)
  | .cat a b => Program.cat (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .single a => Program.single (usingLibrary hw lib a)
  | .flat a => Program.flat (usingLibrary hw lib a)
  | .share a b => Program.share (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .comp a b => Program.comp (f := a.run w) (g := b.run w) (usingLibrary hw lib a) (usingLibrary hw lib b)
  | .choose a b c => Program.choose hw (usingLibrary hw lib a) (usingLibrary hw lib b) (usingLibrary hw lib c)

def interpret (hw : 8 ≤ w) (p : P) : Program w (cap w p) (p.run w) :=
  usingLibrary hw (prepare w) p

/-- A run loads the tree once, then only passes references. -/
def execute (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    Run (start w) (inputCells x + cap w p) (fun J => Ptr J (p.run w x)) :=
  let a := load (start w) x hx
  a.follow ((interpret hw p).run a.out)

theorem execute_spec (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    let r := execute p w hw x hx
    r.out.addr < r.heap.next ∧ r.heap.names r.out.addr = p.run w x ∧
    r.heap.next ≤ 2 + r.work ∧ r.work ≤ inputCells x + cap w p :=
  let r := execute p w hw x hx
  ⟨r.out.range, r.out.spec, r.storage, r.bound⟩

#print axioms execute_spec

/-! ### Address widths and a bit tariff -/

def countStep (a b c : ℕ) := 1 + a + b + c
def nodes (p : P) := measure countStep p

theorem node_step (hw : 8 ≤ w) {a b c d e f : ℕ} (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    countStep a b c ≤ stepCap w d e f := by
  unfold countStep stepCap
  nlinarith

theorem nodes_le (hw : 8 ≤ w) (p : P) : nodes p ≤ cap w p := by
  unfold nodes cap
  induction p <;> simp only [measure] <;> apply node_step hw <;>
    first | assumption | exact Nat.zero_le _

theorem cap_floor (p : P) (w : ℕ) : 512*(w+1)^2 ≤ cap w p := by
  cases p <;> simp only [cap, measure, stepCap] <;> omega

/-- One circuit has at most `5*(w+1)^2` gate records and `5*w+2`
external wires. Each record contains three addresses and a table byte. -/
def slots (w : ℕ) := 20*(w+1)^2 + 5*w + 8
def library (w : ℕ) := 12 * slots w

/-- Count actual assembly actions. Each is charged a sweep of the
circuit's slot budget for copying, shifting and joining wiring lists. -/
def generation (w : ℕ) :=
  (opcodes.map (fun o => ((prepare w).entry o).2)).sum * slots w

theorem assembly_le (w : ℕ) (ops : List Op) :
    (ops.map (fun o => ((prepare w).entry o).2)).sum ≤ ops.length * slots w := by
  induction ops with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Library.generation]
    have := compile_visits o w
    unfold slots at *
    omega

theorem generation_le (w : ℕ) : generation w ≤ (library w)^2 := by
  rw [generation, sq]
  have h : (opcodes.map (fun o => ((prepare w).entry o).2)).sum ≤ library w :=
    assembly_le w opcodes
  exact Nat.mul_le_mul h (by unfold library; omega)

theorem library_le (w : ℕ) (p : P) : library w ≤ cap w p := by
  apply le_trans _ (cap_floor p w)
  unfold library slots
  nlinarith

/-- A deliberately loose *bit* width. This also bounds the number of
addresses, so even a sequential scan can use at most this many probes.
The regions are the heap, code, Boolean library, and control stack. -/
def width (p : P) (w : ℕ) (x : D) :=
  w + inputCells x + 4 * cap w p + 2

theorem regions (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    let r := execute p w hw x hx
    r.heap.next + nodes p + library w + cap w p + w ≤ width p w x := by
  have hn := nodes_le hw p
  have hl := library_le w p
  have h := (execute_spec p w hw x hx).2.2
  unfold width
  omega

theorem address_fits (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    let r := execute p w hw x hx
    let B := width p w x
    r.heap.next < 2 ^ B ∧
    (∀ i, (r.heap.read i).good B (2 ^ B)) ∧
    (∀ i, (r.heap.read i).size < 2 ^ B) ∧
    nodes p + library w + cap w p + w < 2 ^ B := by
  let r := execute p w hw x hx
  let B := width p w x
  have hreg : r.heap.next + nodes p + library w + cap w p + w ≤ B := regions p w hw x hx
  have hB := width_lt B
  have hsize : r.heap.next < 2^B := by omega
  have hwB : w ≤ B := by omega
  refine ⟨hsize, fun i => ?_, fun i => lt_of_le_of_lt (r.heap.fits i) hsize, by
    change nodes p + library w + cap w p + w < 2 ^ B
    omega⟩
  have hv := Cell.good_mono (r.heap.valid i) hsize.le
  change (r.heap.read i).good B (2 ^ B)
  cases he : r.heap.read i <;> rw [he] at hv
  · exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) hwB)
  · exact hv
  · exact hv

/-- Bit tariff for a charged unit at word width `B`. A bounded number
of register transfers, address calculations, comparisons and gate
lookups are charged at `128 * B^2`, which allows a full linear scan of
`B` words of `B` bits, even though addressing is random access. -/
def price (B : ℕ) := 128 * B^2

/-- Setup pays for two sentinel cells, a pass over the fixed syntax and
the measured assembly actions of the width-dependent gate library.
The running charge is that of the actual selected branches and loops. -/
def units (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :=
  2 + nodes p + generation w + (execute p w hw x hx).work

theorem units_bound (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    units p w hw x hx ≤ 4 * (width p w x)^2 := by
  let B := width p w x
  have hwork := (execute p w hw x hx).bound
  have hn := nodes_le hw p
  have hl := library_le w p
  have hbase : 2 + nodes p + (execute p w hw x hx).work ≤ B := by unfold B width; omega
  have hlib : library w ≤ B := by unfold B width; omega
  have hs := (generation_le w).trans (Nat.pow_le_pow_left hlib 2)
  change 2 + nodes p + generation w + (execute p w hw x hx).work ≤ 4 * B^2
  nlinarith

theorem width_bound (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) :
    width p w x ≤ (w + inputCells x + 2)^(rank p + 2) := by
  let A := w + inputCells x + 2
  let X := A ^ rank p
  have ha : 10 ≤ A := by unfold A; omega
  have hx : 1 ≤ X := Nat.pow_pos (by omega : 0 < A)
  have hc : cap w p ≤ X :=
    (cap_bound hw p).trans (Nat.pow_le_pow_left (by unfold A; omega) _)
  have hsmall : A + 4 ≤ A^2 := by nlinarith
  calc
    _ = A + 4 * cap w p := by unfold width A; omega
    _ ≤ (A + 4) * X := by nlinarith
    _ ≤ A^2 * X := Nat.mul_le_mul_right _ hsmall
    _ = _ := by rw [Nat.mul_comm]; exact (pow_add A (rank p) 2).symm

end RAM

/-- A computable exponent attached to the fixed program alone. -/
def degree (p : P) := (RAM.rank p + 2) * 4 + 3

def bitTime (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) : ℕ :=
  RAM.price (RAM.width p w x) * RAM.units p w hw x hx

/-- Polynomial bit cost in the charged heap RAM model. The same program
is used for every width and every admissible input. -/
theorem bit_time (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    bitTime p w hw x hx ≤ (w + inputCells x + 2) ^ degree p := by
  let A := w + inputCells x + 2
  let B := RAM.width p w x
  have ha : 512 ≤ A^3 :=
    (by decide : 512 ≤ 8^3).trans (Nat.pow_le_pow_left (by unfold A; omega) _)
  have hb : B^4 ≤ (A ^ (RAM.rank p + 2))^4 :=
    Nat.pow_le_pow_left (RAM.width_bound p w hw x) _
  calc
    _ ≤ 128 * B^2 * (4 * B^2) := Nat.mul_le_mul_left _ (RAM.units_bound p w hw x hx)
    _ = B^4 * 512 := by ring
    _ ≤ (A ^ (RAM.rank p + 2))^4 * A^3 := Nat.mul_le_mul hb ha
    _ = _ := by rw [← pow_mul, ← pow_add]; rfl

/-! ### Public execution report -/

/-- The externally visible output of the charged machine contains only
the physical memory, the address of the answer and the charge trace. -/
structure Report where
  memory : RAM.Raw
  root : ℕ
  events : List RAM.Event

def runRAM (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) : Report :=
  let r := RAM.execute p w hw x hx
  ⟨r.heap.raw, r.out.addr, r.events⟩

def Report.num (r : Report) : ℕ := (r.memory.read r.root).value

/-- The accounting can be checked directly from the returned trace.
The naming map of the internal correctness proof does not occur here. -/
def Report.bill (r : Report) (p : P) (w : ℕ) (x : D) : ℕ :=
  RAM.price (RAM.width p w x) *
    (2 + RAM.nodes p + RAM.generation w + (r.events.map (RAM.Event.units w)).sum)

theorem runRAM_num (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    (runRAM p w hw x hx).num = (p.run w x).num :=
  (RAM.execute p w hw x hx).out.num_spec

theorem runRAM_bill (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    (runRAM p w hw x hx).bill p w x = bitTime p w hw x hx := by
  let r := RAM.execute p w hw x hx
  unfold Report.bill bitTime RAM.units
  change _ * (_ + (r.events.map (RAM.Event.units w)).sum) = _
  rw [r.trace.receipt.1]

/-- Every block can be replayed in order from the permanent zero block.
The mathematical unfolding of the finite acyclic graph gives exactly
`P.run`. Numeric answers use one root read. -/
theorem runRAM_spec (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    let r := runRAM p w hw x hx
    r.root < r.memory.next ∧
    r.events.foldl RAM.Event.apply (RAM.start w).raw = r.memory ∧
    2 + (r.events.map RAM.Event.cells).sum = r.memory.next ∧
    RAM.denote r.memory.read r.memory.next r.root = p.run w x ∧
    r.num = (p.run w x).num ∧
    r.bill p w x ≤ (w + inputCells x + 2)^degree p := by
  let r := RAM.execute p w hw x hx
  have ho : RAM.Ordered r.heap :=
    r.trace.ordered (fun _ => Nat.two_pow_pos _)
  exact ⟨r.out.range, r.trace.receipt.2.2, r.trace.receipt.2.1,
    (ho.denote_eq _ _ r.out.range).trans r.out.spec, runRAM_num p w hw x hx,
    (runRAM_bill p w hw x hx).le.trans (bit_time p w hw x hx)⟩

#print axioms RAM.address_fits
#print axioms RAM.Library.wiring
#print axioms bit_time
#print axioms runRAM_spec
end Bits
