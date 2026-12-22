import Bits.Decision

/-!
Physical layout for the heap of the interpreter. A tag uses one slot.
All other slots are offset by four, so even reads of interior addresses
have the virtual store's specified default. Addresses count slots.
-/
namespace Bits.Storage
open RAM
variable {w : ℕ} {H J : Heap w} {xs ys : List ℕ} {p : ℕ → ℕ} {i : ℕ}

def fields : Cell → List ℕ
  | .num x => [x]
  | .pair a b => [a,b]
  | .array l => l.length :: l

def tag : Cell → ℕ
  | .num _ => 1
  | .pair _ _ => 2
  | .array _ => 3
def block (c : Cell) := tag c :: (fields c).map (·+4)

@[simp] theorem block_length (c : Cell) : (block c).length = c.size := by
  cases c <;> simp [block,fields,Cell.size]
theorem field_bound (H : Heap w) (c : Cell) (hc : c.good w H.next) :
    ∀ x ∈ block c, x ≤ 2^w + (H.next+c.size) + 4 := by
  have hw : 0 < 2 ^ w := Nat.two_pow_pos _
  intro x hx
  simp only [block,List.mem_cons,List.mem_map] at hx
  rcases hx with rfl | ⟨y,hy,rfl⟩
  · cases c <;> simp only [tag] <;> omega
  · cases c with
    | num n =>
      simp only [fields,List.mem_singleton] at hy
      change n < 2^w at hc
      omega
    | pair a b =>
      simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hy
      change a < H.next ∧ b < H.next at hc; omega
    | array l =>
      change ∀ x ∈ l, x < H.next at hc
      simp only [fields,List.mem_cons] at hy
      rcases hy with rfl | hh
      · simp only [Cell.size]; omega
      · have := hc _ hh; omega

def fetch (p : ℕ → ℕ) (a : ℕ) : Cell :=
  if p a = 1 then .num (p (a+1) - 4)
  else if p a = 2 then .pair (p (a+1) - 4) (p (a+2) - 4)
  else if p a = 3 then .array
    (List.ofFn fun j : Fin (p (a+1) - 4) => p (a+2+j.val) - 4)
  else .num 0

def Span (p : ℕ → ℕ) (i : ℕ) (xs : List ℕ) : Prop :=
  ∀ j (h : j < xs.length), p (i+j) = xs[j]

theorem Span.left (h : Span p i (xs++ys)) : Span p i xs := by
  intro j hj
  rw [h _ (by simp; omega),List.getElem_append_left hj]
theorem Span.right (h : Span p i (xs++ys)) : Span p (i+xs.length) ys := by
  intro j hj
  rw [Nat.add_assoc,h _ (by simpa using hj),List.getElem_append_right (by omega)]
  simp

theorem Span.head {a : ℕ} (h : Span p i (a::xs)) : p i = a := by
  exact h 0 (Nat.succ_pos _)
theorem Span.tail {a : ℕ} (h : Span p i (a::xs)) : Span p (i+1) xs := by
  intro j hj
  rw [show i+1+j=i+(j+1) by omega,h _ (by simpa using hj)]
  simp

theorem Span.read {c : Cell} (h : Span p i (block c)) : fetch p i = c := by
  cases c with
  | num n =>
    change Span p i [1,n+4] at h
    simp [fetch,h.head,h.tail.head]
  | pair a b =>
    change Span p i [2,a+4,b+4] at h
    have hh : p (i+2) = b+4 := h.tail.tail.head
    simp [fetch,h.head,h.tail.head,hh]
  | array l =>
    change Span p i (3::(l.length+4)::l.map (·+4)) at h
    simp only [fetch,h.head,h.tail.head,Nat.add_sub_cancel]
    simp
    apply List.ext_getElem
    · simp
    intro j hj hj'
    rw [List.getElem_ofFn]
    have he : p (i+2+j) = l[j]+4 := by
      have := h.tail.tail j (by simpa using hj')
      simpa using this
    exact (congrArg (· - 4) he).trans (Nat.add_sub_cancel _ _)

theorem Span.interior {c : Cell} (h : Span p i (block c)) {j : ℕ}
    (hj : i < j) (hb : j < i + c.size) : fetch p j = .num 0 := by
  have hh : 4 ≤ p j := by
    have ht := h.tail
    have he : j-(i+1) < ((fields c).map (·+4)).length := by
      have hn := block_length c
      simp only [block,List.length_cons] at hn
      omega
    have eq := ht _ he
    rw [show i+1+(j-(i+1))=j by omega,List.getElem_map] at eq
    omega
  simp [fetch, show p j ≠ 1 by omega, show p j ≠ 2 by omega, show p j ≠ 3 by omega]

structure Layout (H : Heap w) (xs : List ℕ) : Prop where
  len : xs.length = H.next
  extra : ∀ j, H.next ≤ j → H.read j = .num 0
  bounded : ∀ x ∈ xs, x ≤ 2^w + H.next + 4
  matchAt : ∀ p : ℕ → ℕ, Span p 0 xs → ∀ j, j < H.next → fetch p j = H.read j

theorem zeroLayout (w : ℕ) : Layout (start w) (block (.num 0)) := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_⟩
  · intro x hx
    have hw : 0 < 2 ^ w := Nat.two_pow_pos _
    simp [block,tag,fields] at hx; omega
  · intro p h j hj
    by_cases hz : j = 0
    · subst j; exact h.read
    · exact h.interior (by omega) hj

theorem Layout.add (h : Layout H xs) (c : Cell) (hc : c.good w H.next) :
    Layout (push H c hc) (xs ++ block c) := by
  have hp : 0 < c.size := by cases c <;> simp [Cell.size]
  refine ⟨by rw [List.length_append,h.len,block_length];rfl,?_,?_,?_⟩
  · intro j hj
    change H.next + c.size ≤ j at hj
    simp [push,show j ≠ H.next by omega,h.extra j (by omega)]
  · intro y hy
    change y ≤ 2^w + (H.next+c.size) + 4
    rcases List.mem_append.mp hy with hy | hy
    · have := h.bounded y hy; omega
    · exact field_bound H c hc y hy
  · intro q hq j hj
    change j < H.next + c.size at hj
    change _ = if j = H.next then c else H.read j
    have ht : Span q H.next (block c) := by simpa [h.len] using hq.right
    rcases lt_trichotomy j H.next with he|he|he
    · rw [ite_eq_right he.ne]; exact h.matchAt q hq.left _ he
    · rw [ite_eq_left he,he]; exact ht.read
    · rw [ite_eq_right he.ne',h.extra j he.le]; exact ht.interior he hj

def written : Event → List ℕ
  | .write c => block c
  | _ => []
def words (es : List Event) : List ℕ := block (.num 0) ++ es.flatMap written

theorem layout_trace {m : ℕ} {es : List Event} (tr : Trace w H J m es) (h : Layout H xs) :
    Layout J (xs ++ es.flatMap written) := by
  induction tr generalizing xs with
  | empty => simpa
  | write _ c hc => simpa [written] using h.add c hc
  | visit | gates | cycle => simpa [written]
  | append _ _ ih ih' => simpa only [List.flatMap_append,List.append_assoc] using ih' (ih h)

theorem execution (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    Layout (execute p w hw x hx).heap (words (runRAM p w hw x hx).events) :=
  layout_trace (execute p w hw x hx).trace (zeroLayout w)
end Bits.Storage
