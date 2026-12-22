import Bits.Residue
import Bits.Reduction
/-! Input over two symbols. All fields are binary, most significant bit first. -/
namespace Bits.Wire
def put : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, x => put k (x/2) ++ [decide (x%2 = 1)]
def feed (x : ℕ) (b : Bool) : ℕ := x+x+b.toNat
def decode (l : List Bool) := l.foldl feed 0

@[simp] theorem put_length (k x : ℕ) : (put k x).length = k := by
  induction k generalizing x <;> simp [put, *]
theorem decode_put (k x : ℕ) (h : x < 2^k) : decode (put k x) = x := by
  induction k generalizing x with
  | zero => simp [decode,put]; simp at h; omega
  | succ k ih =>
    rw [pow_succ] at h
    unfold decode at *
    rw [put,List.foldl_append,ih (x/2) (by omega)]
    by_cases h' : x%2 = 1 <;> simp [feed,h'] <;> omega
theorem decode_lt (l : List Bool) : decode l < 2^l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [decode]
  | append_singleton l y ih =>
    unfold decode at *
    rw [List.foldl_append,List.length_append,List.length_singleton,pow_succ]
    cases y <;> simp [feed] <;> omega

def header (k : ℕ) := List.replicate k true ++ [false]
def frame (k : ℕ) (fs : List ℕ) := header k ++ fs.flatMap (put k)
theorem payload_length (k : ℕ) (fs : List ℕ) :
    (fs.flatMap (put k)).length = fs.length * k := by
  induction fs <;> simp [*,Nat.add_mul,add_comm]
theorem frame_length (k : ℕ) (fs : List ℕ) :
    (frame k fs).length = k + 1 + fs.length * k := by
  simp [frame,header]; omega
theorem payload_at (k i j : ℕ) (fs : List ℕ) (hi : i < fs.length) (hj : j < k) :
    (fs.flatMap (put k))[i*k+j]? = (put k fs[i])[j]? := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons a fs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [zero_mul,zero_add,List.getElem?_append_left (by simpa using hj)]
      rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [put_length,Nat.succ_mul]; omega),put_length,
        Nat.succ_mul, show i*k+k+j-k=i*k+j by omega,ih i (by simpa using hi)]
      rfl
theorem frame_at (k i j : ℕ) (fs : List ℕ) (hi : i < fs.length) (hj : j < k) :
    (frame k fs)[(k+1)+(i*k+j)]? = (put k fs[i])[j]? := by
  have he : (header k).length = k+1 := by simp [header]
  rw [frame,List.getElem?_append_right (by omega),he,Nat.add_sub_cancel_left,payload_at k i j fs hi hj]

def countStep (p : ℕ × Bool) (x : Bool) : ℕ × Bool :=
  if p.2 then (if x then (p.1+1,true) else (p.1,false)) else p
theorem counted (l : List Bool) : (l.foldl countStep (0,true)).1 ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    generalize l.foldl countStep (0,true) = p at ih ⊢
    unfold countStep
    split_ifs <;> (try dsimp) <;> omega
theorem counted_header (k : ℕ) (xs : List Bool) :
    (header k ++ xs).foldl countStep (0,true) = (k,false) := by
  have h : ∀ t : ℕ, (List.replicate t true).foldl countStep (0,true) = (t,true) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.replicate_succ',List.foldl_append,ih]
      rfl
  rw [header,List.foldl_append,List.foldl_append,h]
  change List.foldl countStep (k,false) xs = _
  induction xs with
  | nil => rfl
  | cons _ l ih => exact ih

structure Game where
  n : ℕ
  d : Fin 4 → ℕ
  r : ℕ
  k : ℕ
  q : Reduction.Table d n
  t : Fin n → ZMod r
  hn : 0 < n
  hr : 0 < r
  hrk : r < 2^k
  hq : ∀ i e, (q i e).val < 2^k

namespace Game
variable (s : Game)
instance instR (s : Game) : NeZero s.r := ⟨s.hr.ne'⟩
instance instN (s : Game) : NeZero s.n := ⟨s.hn.ne'⟩
theorem kpos : 0 < s.k := by
  have h := s.hrk
  have q := s.hr
  by_contra! h'
  rw [show s.k = 0 by omega,pow_zero] at h
  omega

def field (u : ℕ) :=
  if u=0 then s.r
  else if h : (u-1)/5 < s.n then
    if j : (u-1)%5 < 4 then (s.q ⟨_,j⟩ ⟨_,h⟩).val
    else (s.t ⟨_,h⟩).val
  else 0
def fields := List.ofFn (fun j : Fin (5*s.n+1) => s.field j.val)
def wire := frame s.k s.fields
def size := s.wire.length

theorem size_formula : s.size = s.k+1+(5*s.n+1)*s.k := by
  simp [size,wire,frame_length,fields]
theorem field_lt (i : ℕ) : s.field i < 2^s.k := by
  unfold field
  split_ifs
  · exact s.hrk
  · exact s.hq _ _
  · exact (ZMod.val_lt _).trans s.hrk
  · positivity
theorem field_q (i : Fin 4) (e : Fin s.n) :
    s.field (5*e.val+i.val+1) = (s.q i e).val := by
  have hi := i.isLt
  have he := e.isLt
  simp [field,Nat.mul_add_div (show 5>0 by decide),
    Nat.div_eq_of_lt (show i.val < 5 by omega),Nat.mod_eq_of_lt (show i.val < 5 by omega),hi,he]
  congr 2 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt (show i.val < 5 by omega)]
theorem field_t (e : Fin s.n) : s.field (5*e.val+4+1) = (s.t e).val := by
  have he := e.isLt
  simp [field,Nat.mul_add_div (show 5>0 by decide),he]
end Game
end Bits.Wire
