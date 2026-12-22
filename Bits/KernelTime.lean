import Bits.Polynomial

/-!
A standalone charged bound for the dense solver with machine width w.
The dimensions, iteration count and field sizes are all controlled by w.
The returned array is represented by its root pointer in the raw heap.
-/

namespace Bits.KernelCost
open Reduction (Vec row)
open Xor4.Eliminate (lattice)

variable {m n w : ℕ}

theorem cells_vector (x : Vec m n) : inputCells (encV x) = 3*n+2 := by
  rw [encV,inputCells,listCells_eq,List.length_ofFn,List.map_ofFn]
  simp only [Function.comp_def,inputCells,List.ofFn_const,List.sum_replicate,smul_eq_mul]
  omega

theorem cells_matrix (A : List (Vec m n)) :
    inputCells (encL encV A) = A.length * (3*n+3) + 2 := by
  rw [encL,inputCells,listCells_eq,List.length_map,List.map_map]
  simp only [Function.comp_def,cells_vector,List.map_const',List.sum_replicate,smul_eq_mul]
  ring

theorem cells_exact (s : System) :
    inputCells (encode s.b s.R s.L) = (s.R.length + s.L.length) * (3*s.n+3) + 22 := by
  simp only [encode,inputCells,cells_matrix]
  ring

theorem cells_bound (s : System) :
    inputCells (encode s.b s.R s.L) ≤ 32*(s.w+1)^2 := by
  rw [cells_exact]
  have h := Nat.mul_le_mul s.hlen (show 3*s.n+3 ≤ 3*s.w+3 by have := s.hn; omega)
  nlinarith

theorem small_matrix [NeZero m] (A : List (Vec m n)) (hm : m < 2^w) :
    Small w (encL encV A) := by
  rw [encL,Small]
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  rw [encV,Small]
  intro t ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  rw [Small]
  exact (ZMod.val_lt _).trans hm

theorem admissible (s : System) : Small s.w (encode s.b s.R s.L) := by
  let : NeZero s.m := ⟨(Nat.zero_lt_of_lt s.hm).ne'⟩
  have hm := powBound s.hmb s.hb le_rfl
  have hb : s.b ≤ s.w := by have := s.hb; omega
  simp only [encode,Small]
  exact ⟨⟨hm,small s.hn,small hb⟩,small_matrix s.R hm,small_matrix s.L hm⟩

theorem nodes_eq : RAM.nodes program = 583 := by rfl
theorem depth_eq : RAM.depth program = 8 := by rfl

theorem cap_bound (w : ℕ) : RAM.cap w program ≤ 317152*(w+1)^8 := by
  simpa only [nodes_eq,depth_eq] using RAM.cap_depth w program

theorem generation_bound (w : ℕ) : RAM.generation w ≤ 160000*(w+1)^8 := by
  have h : RAM.library w ≤ 400*(w+1)^2 := by
    unfold RAM.library RAM.slots; nlinarith
  calc
    _ ≤ (400*(w+1)^2)^2 := (RAM.generation_le w).trans (Nat.pow_le_pow_left h _)
    _ = 160000*(w+1)^4 := by rw [mul_pow,← pow_mul]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem input_bound (s : System) :
    inputCells (encode s.b s.R s.L) ≤ 32*(s.w+1)^8 :=
  (cells_bound s).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem width_bound (s : System) :
    RAM.width program s.w (encode s.b s.R s.L) ≤ 1300000*(s.w+1)^8 := by
  have := input_bound s
  have := cap_bound s.w
  have : s.w+1 ≤ (s.w+1)^8 := Nat.le_self_pow (by decide) _
  unfold RAM.width
  omega

theorem units_bound (s : System) :
    RAM.units program s.w s.hw (encode s.b s.R s.L) (admissible s) ≤ 500000*(s.w+1)^8 := by
  have h₁ := input_bound s
  have h₂ := cap_bound s.w
  have h₃ := generation_bound s.w
  have h₄ := (RAM.execute program s.w s.hw _ (admissible s)).bound
  have : s.w+1 ≤ (s.w+1)^8 := Nat.le_self_pow (by decide) _
  unfold RAM.units
  rw [nodes_eq]
  omega

def report (s : System) := runRAM program s.w s.hw (encode s.b s.R s.L) (admissible s)

theorem report_bound (s : System) :
    (report s).bill program s.w (encode s.b s.R s.L) ≤
      128 * 1300000^2 * 500000 * (s.w + 1)^24 := by
  rw [report,runRAM_bill]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (width_bound s) 2))
    (units_bound s)).trans_eq ?_
  ring

/-- The result has a fixed depth. Reading its coordinates takes two
successive array lookups followed by a numeric read. -/
def valuesAt (h : RAM.Raw) (i : ℕ) : List (List ℕ) :=
  (h.read i).items.map fun j => (h.read j).items.map fun k => (h.read k).value

def values (S : List (Vec m n)) : List (List ℕ) :=
  S.map fun x => List.ofFn fun j => (x j).val

theorem valuesAt_eq (H : RAM.Heap w) (i : ℕ) (S : List (Vec m n))
    (h : H.names i = encL encV S) : valuesAt H.raw i = values S := by
  let rowValues (v : D) := v.arr.map D.num
  calc
    _ = ((H.read i).items.map H.names).map rowValues := by
      simp only [valuesAt,RAM.Heap.raw,List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply,rowValues,← RAM.items_spec,List.map_map]
      apply List.map_congr_left
      intro k _
      rw [Function.comp_apply,← H.sound k]
      cases H.read k <;> rfl
    _ = _ := by
      rw [RAM.items_spec,h]
      simp only [encL,D.arr,List.map_map,Function.comp_def,rowValues,encV,
        List.map_ofFn,D.num,values]

/-- The raw heap at the result address denotes a list generating the
kernel. Its receipt certifies the stated cost in the charged RAM model. -/
theorem report_spec (s : System) :
    let r := report s
    r.root < r.memory.next ∧
    r.events.foldl RAM.Event.apply (RAM.start s.w).raw = r.memory ∧
    r.bill program s.w (encode s.b s.R s.L) ≤ 128 * 1300000^2 * 500000 * (s.w + 1)^24 ∧
    ∃ S : List (Vec s.m s.n), RAM.denote r.memory.read r.memory.next r.root = encL encV S ∧
      valuesAt r.memory r.root = values S ∧ S.length = s.L.length + s.R.length ∧
      ∀ x, x ∈ lattice S ↔ x ∈ lattice s.L ∧ ∀ r ∈ s.R, row r x = 0 := by
  obtain ⟨hr,he,_,hd,_⟩ := runRAM_spec program s.w s.hw _ (admissible s)
  obtain ⟨S,hs,hl,hk⟩ := program_correct s
  let r := RAM.execute program s.w s.hw _ (admissible s)
  have hv := valuesAt_eq r.heap r.out.addr S (r.out.spec.trans hs)
  exact ⟨hr,he,report_bound s,S,hd.trans hs,hv,hl,hk⟩

#print axioms report_spec
end Bits.KernelCost
