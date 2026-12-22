import Bits.Time

/-!
Finite wiring for scalar instructions. The compiler already guarantees
that all references point into previously available wires. Here we retain
the low output wires, run the circuit on finite lists, serialize the
twelve circuits and read back their actual gate tables and references.
-/

namespace Bits.FiniteWires

def Valid (n : ℕ) (c : Circuit) : Prop :=
  Wired n c.gates ∧ ∀ r ∈ c.output, r.fits (n + c.gates.length)

theorem decode_split (m : Mem) (xs : List Ref) (k : ℕ) :
    decode m xs = decode m (xs.take k) + 2^k * decode m (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp [decode]
  | succ k ih =>
    cases xs with
    | nil => simp [decode]
    | cons r rs =>
      rw [List.take_succ_cons,List.drop_succ_cons,decode,decode,ih rs,pow_succ]
      ring

theorem decode_take (m : Mem) (xs : List Ref) (k : ℕ) :
    decode m (xs.take k) = decode m xs % 2^k := by
  rw [decode_split m xs k,Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt ((Binary.decode_bound _ _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le k xs)))).symm

/-! ### Finite input, evaluation and output -/

def memory (bits : List Bool) : Mem := ⟨bits.length,fun i => bits[i]?.getD false⟩

def push (bits : List Bool) (g : Gate) : List Bool :=
  let v := memory bits
  g.table.eval (g.a.eval v) (g.b.eval v) (g.c.eval v) :: bits

def compute (c : Circuit) (bits : List Bool) : List Bool :=
  let final := c.gates.foldl push bits
  c.output.map (fun r => r.eval (memory final))

def unpack : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * unpack bs + b.toNat

theorem memory_push (g : Gate) (bits : List Bool) :
    memory (push bits g) = Gate.step (memory bits) g := by
  unfold memory Gate.step
  congr 1
  funext i
  cases i <;> rfl

theorem memory_fold (gs : List Gate) (bits : List Bool) :
    memory (gs.foldl push bits) = runGates gs (memory bits) := by
  induction gs generalizing bits with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih,memory_push]
    rfl

theorem fold_length (gs : List Gate) (bits : List Bool) :
    (gs.foldl push bits).length = bits.length + gs.length := by
  induction gs generalizing bits with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    simp only [push,List.length_cons]
    omega

theorem unpack_map (m : Mem) (rs : List Ref) :
    unpack (rs.map (fun r => r.eval m)) = decode m rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,unpack,decode,ih]

theorem compute_eq (c : Circuit) (bits : List Bool) :
    unpack (compute c bits) = c.eval (memory bits) := by
  simp only [compute,Circuit.eval,memory_fold,unpack_map]

def bitsIn (w x y z : ℕ) : List Bool :=
  List.ofFn fun i : Fin (3*w) => input w x y z i.val

theorem bitsIn_memory (w x y z : ℕ) :
    memory (bitsIn w x y z) = input w x y z := by
  unfold memory input
  congr 1
  · exact List.length_ofFn
  · funext i
    by_cases hi : i < 3*w
    · simp [bitsIn,input,hi]
    · simp [bitsIn,input,hi,show ¬i < w by omega,show ¬i < 2*w by omega]

/-- Retain the low w output wires of the exact arithmetic circuit. -/
def scalar (o : Op) (w : ℕ) : Circuit :=
  ⟨(compile o w).gates,(compile o w).output.take w⟩

theorem scalar_wired (o : Op) (w : ℕ) : Valid (3*w) (scalar o w) :=
  ⟨(compile_wired o w).1,fun r h => (compile_wired o w).2 r (List.mem_of_mem_take h)⟩

theorem scalar_length (o : Op) (w : ℕ) :
    (scalar o w).gates.length = (compile o w).gates.length := rfl

theorem scalar_output (o : Op) (w : ℕ) :
    (scalar o w).output.length = w := by
  simp only [scalar,List.length_take,compile_width]
  omega

theorem scalar_eval (o : Op) (w x y z : ℕ) (hx : x < 2^w) (hy : y < 2^w) (hz : z < 2^w) :
    unpack (compute (scalar o w) (bitsIn w x y z)) = o.eval x y z % 2^w := by
  rw [compute_eq,bitsIn_memory]
  change decode _ ((compile o w).output.take w) = _
  rw [decode_take]
  exact congrArg (fun v => v % 2^w) (compile_eval o w x y z hx hy hz)

theorem scalar_machine (o : Op) (w : ℕ) (x y z : D) :
    D.n (unpack (compute (scalar o w) (bitsIn w (digit w x) (digit w y) (digit w z)))) =
      machine w o x y z := by
  have fit (v : D) : digit w v < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [scalar_eval _ _ _ _ _ (fit _) (fit _) (fit _)]
  rfl

/-! ### Uniform address width -/

def addrBits (w : ℕ) := 2*w+4

theorem address_bound (w : ℕ) : 3*w + 5*(w+1)^2 < 2 ^ addrBits w := by
  calc
    _ ≤ 8*(w+1)^2 := by nlinarith
    _ ≤ 8*(2^w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
    _ < 16*(2^w)^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by rw [addrBits, Nat.mul_comm 2 w, pow_add, pow_mul, mul_comm]; rfl

theorem range_mono {n l : ℕ} {r : Ref} (h : r.fits n) (hl : n ≤ l) : r.fits l := by
  cases r with
  | lit => trivial
  | idx => exact Nat.lt_of_lt_of_le h hl

theorem ready_bounded {gs : List Gate} {n l : ℕ} (h : Wired n gs) (hl : n + gs.length ≤ l) :
    ∀ g ∈ gs, g.fits l := by
  induction gs generalizing n with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons] at hl
    obtain ⟨hg,hs⟩ := h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have hnl : n ≤ l := by omega
      exact ⟨range_mono hg.1 hnl,range_mono hg.2.1 hnl,range_mono hg.2.2 hnl⟩
    · exact ih hs (by omega) t ht

theorem scalar_fits (o : Op) (w : ℕ) :
    3*w + (scalar o w).gates.length < 2 ^ addrBits w := by
  rw [scalar_length]
  exact (Nat.add_le_add_left (compile_length o w) _).trans_lt (address_bound w)

/-! ### A binary description with an explicit decoder -/

def packNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, x => Binary.digit x :: packNat k (x/2)

@[simp] theorem packNat_length (k x : ℕ) : (packNat k x).length = k := by
  induction k generalizing x <;> simp [packNat, *]

theorem unpack_packNat {k x : ℕ} (h : x < 2^k) : unpack (packNat k x) = x := by
  induction k generalizing x with
  | zero => rw [pow_zero] at h; simp [packNat,unpack]; omega
  | succ k ih =>
    rw [pow_succ] at h
    rw [packNat,unpack,ih (x := x/2) (by omega),Binary.digit_toNat]
    omega

def packRef (k : ℕ) : Ref → List Bool
  | .lit t => true :: t :: List.replicate k false
  | .idx i => false :: false :: packNat k i

def readRef (k : ℕ) : List Bool → Ref
  | true :: t :: _ => .lit t
  | false :: _ :: xs => .idx (unpack (xs.take k))
  | _ => .lit false

@[simp] theorem packRef_length (k : ℕ) (r : Ref) : (packRef k r).length = k+2 := by
  cases r <;> simp [packRef]

theorem take_front {α : Type} {k : ℕ} {a : List α} (b : List α) (ha : a.length = k) :
    (a ++ b).take k = a := by rw [← ha,List.take_left]
theorem drop_front {α : Type} {k : ℕ} {a : List α} (b : List α) (ha : a.length = k) :
    (a ++ b).drop k = b := by rw [← ha,List.drop_left]

theorem read_packRef (k : ℕ) (r : Ref) (s : List Bool) (hr : r.fits (2^k)) :
    readRef k (packRef k r ++ s) = r := by
  cases r with
  | lit => rfl
  | idx i =>
    change Ref.idx (unpack ((packNat k i ++ s).take k)) = _
    rw [take_front s (packNat_length k i),unpack_packNat hr]

def packGate (k : ℕ) (g : Gate) : List Bool :=
  let t := g.table
  t.v000 :: t.v001 :: t.v010 :: t.v011 :: t.v100 :: t.v101 :: t.v110 :: t.v111 ::
    (packRef k g.a ++ (packRef k g.b ++ packRef k g.c))

def readGate (k : ℕ) : List Bool → Gate
  | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: s =>
    let tail := s.drop (k+2)
    ⟨⟨t0,t1,t2,t3,t4,t5,t6,t7⟩,readRef k s,readRef k tail,readRef k (tail.drop (k+2))⟩
  | _ => ⟨Table.ofFun (fun _ _ _ => false),.lit false,.lit false,.lit false⟩

def gateBits (k : ℕ) := 8+3*(k+2)

@[simp] theorem packGate_length (k : ℕ) (g : Gate) : (packGate k g).length = gateBits k := by
  simp only [packGate,gateBits,List.length_cons,List.length_append,packRef_length]
  omega

theorem read_packGate (k : ℕ) (g : Gate) (s : List Bool) (hg : g.fits (2^k)) :
    readGate k (packGate k g ++ s) = g := by
  simp only [packGate,List.cons_append,List.append_assoc,readGate,
    drop_front _ (packRef_length _ _),read_packRef _ _ _ hg.1,
    read_packRef _ _ _ hg.2.1,read_packRef _ _ _ hg.2.2]

def readMany {α : Type} (size : ℕ) (f : List Bool → α) : ℕ → List Bool → List α
  | 0, _ => []
  | n+1, s => f s :: readMany size f n (s.drop size)

theorem readMany_flatMap {α : Type} {size : ℕ} (f : List Bool → α) (enc : α → List Bool)
    (hlen : ∀ a, (enc a).length = size) (xs : List α) (s : List Bool)
    (h : ∀ a ∈ xs, ∀ tail, f (enc a ++ tail) = a) :
    readMany size f xs.length (xs.flatMap enc ++ s) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,readMany,List.flatMap_cons,List.append_assoc,
      h a List.mem_cons_self,drop_front _ (hlen a),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem flatMap_length {α : Type} {size : ℕ} (enc : α → List Bool)
    (hlen : ∀ a, (enc a).length = size) (xs : List α) :
    (xs.flatMap enc).length = xs.length * size := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,hlen,ih,List.length_cons,Nat.succ_mul,add_comm]

def packCircuit (w : ℕ) (c : Circuit) : List Bool :=
  let k := addrBits w
  packNat k c.gates.length ++ (c.gates.flatMap (packGate k) ++ c.output.flatMap (packRef k))

def readCircuit (w : ℕ) (s : List Bool) : Circuit :=
  let k := addrBits w
  let n := min (unpack (s.take k)) (5*(w+1)^2)
  let t := s.drop k
  ⟨readMany (gateBits k) (readGate k) n t,
   readMany (k+2) (readRef k) w (t.drop (n * gateBits k))⟩

theorem read_packCircuit_append (w : ℕ) (c : Circuit) (tail : List Bool)
    (hw : Valid (3*w) c)
    (hg : c.gates.length ≤ 5*(w+1)^2) (ho : c.output.length = w) :
    readCircuit w (packCircuit w c ++ tail) = c := by
  let k := addrBits w
  have fit : 3*w + c.gates.length < 2^k :=
    (Nat.add_le_add_left hg _).trans_lt (address_bound w)
  have hc : c.gates.length < 2^k := by omega
  have hgates := readMany_flatMap (readGate k) (packGate k) (packGate_length k)
    c.gates (c.output.flatMap (packRef k) ++ tail)
    (fun g h s => read_packGate k g s (ready_bounded hw.1 fit.le g h))
  have houts := readMany_flatMap (readRef k) (packRef k) (packRef_length k)
    c.output tail (fun r h s => read_packRef k r s (range_mono (hw.2 r h) fit.le))
  rw [ho] at houts
  have hlen := flatMap_length (packGate k) (packGate_length k) c.gates
  dsimp only [k] at hc hgates houts hlen
  simp only [readCircuit,packCircuit,List.append_assoc,take_front _ (packNat_length _ _),
    drop_front _ (packNat_length _ _),unpack_packNat hc,min_eq_left hg,
    drop_front _ hlen,hgates,houts]

theorem read_packCircuit (w : ℕ) (c : Circuit) (hw : Valid (3*w) c)
    (hg : c.gates.length ≤ 5*(w+1)^2) (ho : c.output.length = w) :
    readCircuit w (packCircuit w c) = c := by
  simpa only [List.append_nil] using read_packCircuit_append w c [] hw hg ho

theorem packCircuit_length (w : ℕ) (c : Circuit) :
    (packCircuit w c).length = addrBits w + (c.gates.length * gateBits (addrBits w) +
      c.output.length * (addrBits w + 2)) := by
  simp only [packCircuit,List.length_append,packNat_length,
    flatMap_length _ (packGate_length _),flatMap_length _ (packRef_length _)]

def description (o : Op) (w : ℕ) := packCircuit w (scalar o w)

theorem description_length (o : Op) (w : ℕ) :
    (description o w).length ≤ 134 * (w+1)^3 := by
  rw [description,packCircuit_length,scalar_length,scalar_output]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (compile_length o w)) _) _) ?_
  unfold gateBits addrBits
  nlinarith [Nat.zero_le (w^3)]

theorem description_read (o : Op) (w : ℕ) :
    readCircuit w (description o w) = scalar o w :=
  read_packCircuit w _ (scalar_wired o w) (by rw [scalar_length]; exact compile_length o w)
    (scalar_output o w)

/-- The circuit description, its addressing discipline, and the result on
three finite input words. No unbounded address is needed to evaluate it. -/
theorem finite_machine (o : Op) (w : ℕ) :
    let data := description o w
    let c := readCircuit w data
    data.length ≤ 134 * (w+1)^3 ∧ Valid (3*w) c ∧
      c.gates.length ≤ 5*(w+1)^2 ∧
      ∀ x y z : D, let bits := bitsIn w (digit w x) (digit w y) (digit w z)
                   bits.length = 3*w ∧ (compute c bits).length = w ∧
                   D.n (unpack (compute c bits)) = machine w o x y z := by
  dsimp only
  rw [description_read]
  refine ⟨description_length o w,scalar_wired o w,?_,?_⟩
  · rw [scalar_length]; exact compile_length o w
  · intro x y z
    exact ⟨List.length_ofFn,by simp [compute,scalar_output],scalar_machine o w x y z⟩

/-! ### Layout of the whole scalar library -/

def operations : List Op := RAM.opcodes

def slot : Op → Fin 12
  | .zero => 0
  | .one => 1
  | .copy => 2
  | .add => 3
  | .sub => 4
  | .mul => 5
  | .div => 6
  | .mod => 7
  | .eq => 8
  | .lt => 9
  | .le => 10
  | .sel => 11

theorem operation_slot (o : Op) : operations.get (slot o) = o := by cases o <;> rfl

def pageBits (w : ℕ) := 134 * (w+1)^3
def page (w : ℕ) (o : Op) : List Bool :=
  let d := description o w
  d ++ List.replicate (pageBits w - d.length) false

theorem page_length (w : ℕ) (o : Op) : (page w o).length = pageBits w := by
  simp only [page,List.length_append,List.length_replicate]
  exact Nat.add_sub_of_le (description_length o w)

def library (w : ℕ) : List Bool := operations.flatMap (page w)
def fetch (w : ℕ) (o : Op) (s : List Bool) : Circuit :=
  readCircuit w (s.drop ((slot o).val * pageBits w))

theorem drop_entry {α : Type} {size : ℕ} (f : α → List Bool)
    (hlen : ∀ a, (f a).length = size) (xs : List α) (i : Fin xs.length) :
    ∃ tail, (xs.flatMap f).drop (i.val * size) = f (xs.get i) ++ tail := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => exact ⟨xs.flatMap f,by simp⟩
    | succ i =>
      obtain ⟨tail,ht⟩ := ih ⟨i,by simpa using hi⟩
      refine ⟨tail,?_⟩
      simp only [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (i * size) size,
        ← List.drop_drop,drop_front _ (hlen a)]
      exact ht

theorem fetch_library (w : ℕ) (o : Op) : fetch w o (library w) = scalar o w := by
  obtain ⟨tail,h⟩ := drop_entry _ (page_length w) operations (slot o)
  rw [fetch,library,h,operation_slot,page]
  rw [List.append_assoc]
  exact read_packCircuit_append w _ _ (scalar_wired o w)
    (by rw [scalar_length]; exact compile_length o w) (scalar_output o w)

theorem library_length (w : ℕ) : (library w).length = 12 * pageBits w :=
  flatMap_length _ (page_length w) operations

theorem library_size (w : ℕ) : (library w).length ≤ (RAM.library w)^2 := by
  rw [library_length,pageBits]
  have h : 60 * (w+1)^2 ≤ RAM.library w := by unfold RAM.library RAM.slots; nlinarith
  calc
    _ ≤ 3600 * (w+1)^4 := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide : 12*134 ≤ 3600)
        (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
    _ = (60 * (w+1)^2)^2 := by ring
    _ ≤ (RAM.library w)^2 := Nat.pow_le_pow_left h _

theorem library_region (p : P) (w : ℕ) (x : D) :
    (library w).length ≤ RAM.library w * RAM.width p w x ∧
    gateBits (addrBits w) ≤ RAM.width p w x := by
  have hl := RAM.library_le w p
  constructor
  · have h : RAM.library w ≤ RAM.width p w x := by unfold RAM.width; omega
    exact (library_size w).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ h)
  · unfold gateBits addrBits RAM.width
    have := RAM.cap_floor p w
    nlinarith

/-- Even the smaller 16w-bit slots of the physical memory suffice for
the packed pages, and a single gate record fits in one such slot. -/
theorem compact_region (w : ℕ) (hw : 8 ≤ w) :
    (library w).length ≤ RAM.library w * (16*w) ∧ gateBits (addrBits w) ≤ 16*w := by
  constructor
  · rw [library_length,pageBits,RAM.library,RAM.slots]
    have h : 134*(w+1) ≤ 20*(16*w) := by omega
    calc
      _ = 12 * (134*(w+1)*(w+1)^2) := by ring
      _ ≤ 12 * (20*(16*w)*(w+1)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ ≤ _ := by nlinarith
  · unfold gateBits addrBits
    omega

/-- The gate evaluation itself never requires more than the three
input words and one new bit per Boolean gate. -/
theorem wire_count (w : ℕ) (o : Op) (x y z : ℕ) :
    ((fetch w o (library w)).gates.foldl push (bitsIn w x y z)).length ≤
      3*w + 5*(w+1)^2 := by
  rw [fetch_library,fold_length,scalar_length,bitsIn,List.length_ofFn]
  exact Nat.add_le_add_left (compile_length o w) _

/-- Fetching any of the twelve instructions from the finite library
preserves the exact gate count charged to the RAM and the returned value. -/
theorem charged_scalar {w : ℕ} {H : RAM.Heap w} {x y z : D}
    (lib : RAM.Library w) (o : Op) (a : RAM.Ptr H x) (b : RAM.Ptr H y) (c : RAM.Ptr H z) :
    let net := fetch w o (library w)
    let bits := bitsIn w a.num b.num c.num
    let r := RAM.scalar lib o a b c
    Valid (3*w) net ∧ bits.length = 3*w ∧
    (compute net bits).length = w ∧ r.work = 2 + net.gates.length ∧
    D.n (unpack (compute net bits)) = r.heap.names r.out.addr := by
  dsimp only
  rw [fetch_library]
  refine ⟨scalar_wired o w,List.length_ofFn,by simp [compute,scalar_output],?_,?_⟩
  · change 2 + (lib.entry o).1.gates.length = _
    rw [lib.net,scalar_length]
  rw [(RAM.scalar lib o a b c).out.spec]
  have h := scalar_machine o w x y z
  simp only [digit,← a.num_spec,← b.num_spec,← c.num_spec,Nat.mod_eq_of_lt a.num_lt,
    Nat.mod_eq_of_lt b.num_lt,Nat.mod_eq_of_lt c.num_lt] at h
  exact h

#print axioms finite_machine
#print axioms library_region
#print axioms compact_region
#print axioms charged_scalar
end Bits.FiniteWires
