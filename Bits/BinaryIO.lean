import Bits.Physical
import Bits.Encoding
import Bits.FiniteWires

/-! Unary width generation by two scans. The bit interface returns one
Boolean by reading two adjacent words at the root of the physical heap. -/
namespace Bits.BinaryIO
open Wire Storage
open Xor4 Xor4.Quantum Xor4.Communication

/-- Streaming copy: a pair consists of the output and the number of
bit moves, including a fixed allowance for advancing the two heads. -/
def loadBits : List Bool → List D × ℕ
  | [] => ([],1)
  | b::l => let (d,c) := loadBits l; (bit b :: d, c+8)

theorem loadBits_spec (l : List Bool) :
    loadBits l = (l.map bit,1+8*l.length) := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [loadBits,ih,List.map_cons,List.length_cons]; congr 1

def inner : List Bool → List Bool × ℕ
  | [] => ([],2)
  | _::s => let (a,t) := inner s; (List.replicate 8 true ++ a, t+16)

def outer (s : List Bool) : List Bool → List Bool × ℕ
  | [] => ([],2)
  | _::l =>
    let (a,t) := inner s
    let (b,u) := outer s l
    (a++b,t+u+4+s.length)

def ticks (l : List Bool) := outer (false::false::l) (false::false::l)

theorem inner_spec (l : List Bool) :
    (inner l).1.length = 8*l.length ∧ (inner l).2 = 2+16*l.length := by
  induction l with
  | nil => simp [inner]
  | cons x l ih => simp only [inner,List.length_append,List.length_replicate,List.length_cons]; omega

theorem outer_spec (s l : List Bool) :
    (outer s l).1.length = l.length*(8*s.length) ∧
    (outer s l).2 = 2+l.length*(6+17*s.length) := by
  induction l with
  | nil => simp [outer]
  | cons x l ih =>
    simp only [outer,List.length_append,List.length_cons,Nat.succ_mul, ih.1, ih.2,
      (inner_spec s).1,(inner_spec s).2]
    omega

theorem ticks_spec (l : List Bool) :
    (ticks l).1.length = width l.length ∧
    (ticks l).2 = 2+(l.length+2)*(6+17*(l.length+2)) := by
  unfold ticks
  rw [(outer_spec _ _).1,(outer_spec _ _).2]
  simp only [List.length_cons,width]
  exact ⟨by ring, True.intro⟩

def initialized (l : List Bool) := D.a (loadBits l).1
def wordWidth (l : List Bool) := (ticks l).1.length
theorem init_eq (l : List Bool) : initialized l = Wire.input l := by
  rw [initialized,loadBits_spec]; rfl
theorem w_eq (l : List Bool) : wordWidth l = width l.length := (ticks_spec l).1

def execute (l : List Bool) :=
  runRAM program (wordWidth l) (by rw [w_eq]; exact width_ok _) (initialized l)
    (by rw [init_eq,w_eq]; exact input_ok l)

theorem exec_eq (l : List Bool) : execute l = report l := by
  simp only [execute,w_eq,init_eq,report]

/-- At most two physical slots are read. Only a tag 1 followed by the
payload 1 + 4 encodes acceptance. -/
def readReply (p : ℕ → ℕ) (i : ℕ) : Bool := decide (p i = 1 ∧ p (i+1) = 5)
theorem reply (p : ℕ → ℕ) (i : ℕ) :
    readReply p i = true ↔ (fetch p i).value = 1 := by
  simp only [readReply,decide_eq_true_eq,fetch]
  split_ifs <;> simp only [RAM.Cell.value] <;> omega
def answer (l : List Bool) : Bool :=
  let r := execute l
  let w := wordWidth l
  readReply (peek (slot w) (image w r)) r.root

theorem answer_iff (l : List Bool) : answer l = true ↔ value l = 1 := by
  simp only [answer,exec_eq,w_eq,reply]
  exact Iff.of_eq (congrArg (· = 1) (physical_eq l))

/-- The extra charge includes the input copy, two padding bits, unary
width generation and a generous quadratic allowance for the final
address arithmetic, word transfers and output comparison. -/
def extra (l : List Bool) :=
  (loadBits l).2 + 2 + (ticks l).2 + 2*(slot (wordWidth l) + 1)^2

theorem extra_le (l : List Bool) : extra l ≤ overhead l := by
  rw [extra,loadBits_spec,(ticks_spec _).2,w_eq,slot]
  simp only [overhead]
  have hh : 32 ≤ width l.length :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega : 2 ≤ l.length+2) 2)
  have he : (l.length+2)*(l.length+2)*8 = width l.length := by unfold width; ring
  have hh' : 1 + 8*l.length + 2 + (2 + (l.length+2)*(6+17*(l.length+2))) ≤
      32 * width l.length := by nlinarith [fits l.length]
  have ht := Nat.pow_le_pow_right (by omega : 0 < width l.length + 1) (by decide : 2 ≤ 3)
  nlinarith

def bill (l : List Bool) :=
  extra l + (execute l).bill program (wordWidth l) (initialized l)

theorem bill_le (l : List Bool) : bill l ≤ charge l := by
  rw [bill, exec_eq, w_eq, init_eq]
  exact Nat.add_le_add_right (extra_le l) _

theorem complexity (l : List Bool) :
    bill l ≤ 129*11000000^3 * 9^42 * (l.length+2)^84 :=
  (bill_le l).trans (time_bound l)

theorem language (l : List Bool) :
    (answer l = true ↔ Language l) ∧
    bill l ≤ 129*11000000^3 * 9^42 * (l.length+2)^84 :=
  ⟨(answer_iff l).trans (total l).2.1, complexity l⟩

theorem certificate (s : Game) (p : Fin s.n → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (answer s.wire = Algorithm.runGame s.q s.t) ∧
    (answer s.wire = Modular.runModulus s.q s.t) ∧
    (answer s.wire = true ↔ commutingValue s.q s.t p = 1) ∧
    (answer s.wire = true ↔ tensorValue s.q s.t p = 1) ∧
    (answer s.wire = true ↔ TensorPerfect s.q s.t) ∧
    (answer s.wire = true ↔ LatticeTest s.q s.t) ∧
    (answer s.wire = true ↔ Interactive s.q s.t) ∧
    bill s.wire ≤ 129*11000000^3 * 9^42 * (s.wire.length+2)^84 := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := certified s p hp ht
  have hx := answer_iff s.wire
  have hb (v : Bool) (hv : value s.wire = v.toNat) : answer s.wire = v := by
    apply Bool.eq_iff_iff.mpr
    rw [hx,hv]
    cases v <;> simp
  exact ⟨hb _ a,hb _ b,hx.trans c,hx.trans d,hx.trans e,hx.trans f,hx.trans g,complexity _⟩

end Bits.BinaryIO
