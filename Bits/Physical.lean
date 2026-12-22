import Bits.Storage

namespace Bits.Storage
open RAM
open Wire (put read decode decode_put takeBits payload_at payload_length)
variable {w : ℕ} {H : Heap w} {xs : List ℕ}

/-- Only the length of the original stream is needed to choose this
physical slot width. The larger accounting width is an upper bound. -/
def slot (w : ℕ) := 16*w
def tape (k : ℕ) (xs : List ℕ) := xs.flatMap (put k)
def peek (k : ℕ) (bits : List Bool) (a : ℕ) := read bits (a*k) k
def readAt (k : ℕ) (bits : List Bool) := fetch (peek k bits)

theorem span_tape (k : ℕ) (h : ∀ x ∈ xs, x < 2 ^ k) : Span (peek k (tape k xs)) 0 xs := by
  intro i hi
  rw [zero_add]
  have he : takeBits (tape k xs) (i*k) k = put k xs[i] := by
    apply List.ext_getElem
    · simp [takeBits]
    intro j _ hj
    have hu : j < k := by simpa using hj
    simp only [takeBits, List.getElem_ofFn, tape, payload_at k i j xs hi hu,
      List.getElem?_eq_getElem hj, Option.getD_some]
  unfold peek Wire.read
  rw [he,decode_put _ _ (h _ (List.getElem_mem _))]

theorem capacity {w : ℕ} (hw : 32 ≤ w) :
    2^w + Wire.bound w + 4 < 2^(slot w) := by
  have he : w+1 ≤ 2^w := Nat.lt_two_pow_self
  have hp : (w+1)^14 ≤ (2^w)^14 := Nat.pow_le_pow_left he _
  have hx : 2^w ≤ (2^w)^14 := Nat.le_self_pow (by decide) _
  have hy : 11000006 ≤ 2^(w*2) :=
    (by decide : 11000006 ≤ 2^24).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hz : 0 < 2^w := Nat.two_pow_pos _
  rw [slot,show 16*w=w*14+w*2 by omega,pow_add,pow_mul 2 w 14]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hy)
  unfold Wire.bound
  omega

theorem slot_le (p : P) (w : ℕ) (x : D) : slot w ≤ RAM.width p w x := by
  have h := cap_floor p w
  unfold slot RAM.width
  nlinarith

theorem layout_read (h : Layout H xs) (hw : 32 ≤ w)
    (hs : H.next ≤ Wire.bound w) (a : ℕ) (ha : a < H.next) :
    readAt (slot w) (tape (slot w) xs) a = H.read a :=
  h.matchAt _ (span_tape _ (fun x hx =>
    (h.bounded x hx).trans_lt (lt_of_le_of_lt (by omega) (capacity hw)))) a ha

def image (w : ℕ) (r : Report) := tape (slot w) (words r.events)
theorem realize (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x)
    (h32 : 32 ≤ w) (hs : RAM.width p w x ≤ Wire.bound w) :
    let r := runRAM p w hw x hx
    let bits := image w r
    bits.length = r.memory.next * slot w ∧
    bits.length ≤ (RAM.width p w x)^2 ∧
    (∀ i, i < r.memory.next → readAt (slot w) bits i = r.memory.read i) ∧
    (readAt (slot w) bits r.root).value = (p.run w x).num := by
  let r := runRAM p w hw x hx
  let a := execute p w hw x hx
  let bits := image w r
  have lay := execution p w hw x hx
  have he : bits.length = r.memory.next * slot w :=
    (payload_length _ _).trans (congrArg (· * slot w) lay.len)
  have hc := regions p w hw x hx
  have hb : a.heap.next ≤ RAM.width p w x :=
    le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) hc)))
  have readback : ∀ i, i < r.memory.next → readAt (slot w) bits i = r.memory.read i :=
    layout_read lay h32 (hb.trans hs)
  refine ⟨he, he.le.trans ?_, readback, ?_⟩
  · rw [sq]; exact Nat.mul_le_mul hb (slot_le p w x)
  · change (readAt (slot w) bits r.root).value = _
    rw [readback r.root a.out.range]
    exact runRAM_num p w hw x hx

structure ImageOK (w B : ℕ) (r : Report) : Prop where
  length : (image w r).length = r.memory.next * (16*w)
  space : (image w r).length ≤ B^2
  lookup : ∀ i, i < r.memory.next → readAt (slot w) (image w r) i = r.memory.read i
  answer : (readAt (slot w) (image w r) r.root).value = r.num

theorem realized (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x)
    (h32 : 32 ≤ w) (hs : RAM.width p w x ≤ Wire.bound w) :
    ImageOK w (RAM.width p w x) (runRAM p w hw x hx) := by
  have h := realize p w hw x hx h32 hs
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (runRAM_num p w hw x hx).symm⟩
end Bits.Storage

namespace Bits.Wire
open Bits.Storage
def stored (l : List Bool) := image (width l.length) (report l)
def physical (l : List Bool) := (readAt (slot (width l.length)) (stored l) (report l).root).value

theorem physical_spec (l : List Bool) :
    ImageOK (width l.length) (RAM.width program (width l.length) (input l)) (report l) := by
  unfold report
  exact realized program (width l.length) (width_ok _) (input l) (input_ok l)
    (by unfold width; exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega : 2 ≤ l.length+2) 2))
    (footprint l)

theorem physical_eq (l : List Bool) : physical l = value l := by
  unfold physical value stored
  exact (physical_spec l).answer

theorem physical_bound (l : List Bool) : (stored l).length ≤ charge l := by
  have h := (physical_spec l).space
  apply h.trans
  rw [charge_eq]
  unfold cost bitTime RAM.price
  apply le_trans _ (Nat.le_add_left _ _)
  have ht : 1 ≤ RAM.units program (width l.length) (width_ok _) (input l) (input_ok l) := by
    exact le_trans (by decide : 1 ≤ 2) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)) (Nat.le_mul_of_pos_right _ ht)

end Bits.Wire
