import Bits.BinaryIO

/-! A serial realization of the wire lookups in the arithmetic library.
Addresses are read low bit first. For each bit an entire wire tape is
filtered by parity, with a scratch tape for the result. The input tape is
preserved. The cost includes tape sweeps, rewinds, gate and output bits. -/
namespace Bits.Probes
open FiniteWires

def thin (b : Bool) : List Bool → List Bool
  | [] => []
  | [x] => if b then [] else [x]
  | x :: y :: xs => (if b then y else x) :: thin b xs

theorem thin_len (b : Bool) (l : List Bool) : 2*(thin b l).length ≤ l.length + 1 := by
  match l with
  | [] => simp [thin]
  | [x] => cases b <;> simp [thin]
  | x :: y :: xs =>
    have ih := thin_len b xs
    simp only [thin,List.length_cons]
    omega

theorem thin_get (b : Bool) (l : List Bool) (n : ℕ) :
    (thin b l)[n]? = l[2*n+b.toNat]? := by
  induction n generalizing l with
  | zero =>
    match l with
    | [] => simp [thin]
    | [x] => cases b <;> rfl
    | x::y::xs => cases b <;> rfl
  | succ n ih =>
    rw [show 2*(n+1)+b.toNat = (2*n+b.toNat+1)+1 by omega]
    match l with
    | [] => simp [thin]
    | [x] => cases b <;> simp [thin]
    | x::y::xs => simpa only [thin,List.getElem?_cons_succ] using ih xs

/-- A complete sweep in each direction, a scratch copy, a rewind
and head control are charged six units per position including the end. -/
def seek (t : List Bool) : List Bool → Bool × ℕ
  | [] => (t[0]?.getD false,1)
  | b::d =>
    let s := seek (thin b t) d
    (s.1,6*(t.length+1)+s.2)

theorem seek_spec (t d : List Bool) :
    (seek t d).1 = t[unpack d]?.getD false ∧
    (seek t d).2 ≤ 16*(t.length+d.length+1) := by
  induction d generalizing t with
  | nil => simp only [seek,unpack,List.length_nil]; exact ⟨trivial,by omega⟩
  | cons b d ih =>
    obtain ⟨eq,h⟩ := ih (thin b t)
    simp only [seek,eq,thin_get,unpack,List.length_cons]
    have := thin_len b t
    exact ⟨trivial, by omega⟩

def probe (t : List Bool) : List Bool → Bool × ℕ
  | true::b::ds => (b,2+ds.length)
  | false::_::ds => let s := seek t ds; (s.1,2+s.2)
  | _ => (false,2)

theorem probe_spec (t : List Bool) (k : ℕ) (r : Ref) (hr : r.fits (2^k)) :
    (probe t (packRef k r)).1 = r.eval (memory t) ∧
    (probe t (packRef k r)).2 ≤ 16*(t.length+k+2) := by
  cases r with
  | lit b =>
    simp only [packRef,probe,Ref.eval,List.length_replicate]
    exact ⟨trivial,by omega⟩
  | idx i =>
    change i < 2 ^ k at hr
    obtain ⟨eq,h⟩ := seek_spec t (packNat k i)
    rw [packNat_length] at h
    simp only [packRef,probe,eq,unpack_packNat hr,Ref.eval,memory]
    exact ⟨trivial,by omega⟩

def one (k : ℕ) (t : List Bool) (g : Gate) : List Bool × ℕ :=
  let a := probe t (packRef k g.a)
  let b := probe t (packRef k g.b)
  let c := probe t (packRef k g.c)
  (g.table.eval a.1 b.1 c.1 :: t, a.2+b.2+c.2+16)

def stages (k : ℕ) (t : List Bool) : List Gate → List Bool × ℕ
  | [] => (t,0)
  | g::gs =>
    let u := one k t g
    let v := stages k u.1 gs
    (v.1,u.2+v.2)

def out (k : ℕ) (t : List Bool) : List Ref → List Bool × ℕ
  | [] => ([],0)
  | r::rs =>
    let u := probe t (packRef k r)
    let v := out k t rs
    (u.1 :: v.1, u.2+1+v.2)

def serial (k : ℕ) (t : List Bool) (c : Circuit) : List Bool × ℕ :=
  let u := stages k t c.gates
  let v := out k u.1 c.output
  (v.1,t.length+u.2+v.2)

theorem stages_spec (k B : ℕ) (t : List Bool) (gs : List Gate)
    (h : Wired t.length gs) (hf : t.length+gs.length < 2^k)
    (hw : t.length+gs.length+k+2 ≤ B) :
    (stages k t gs).1 = gs.foldl push t ∧
    (stages k t gs).2 ≤ gs.length*(64*B) := by
  induction gs generalizing t with
  | nil => simp [stages]
  | cons g gs ih =>
    rw [List.length_cons] at hw hf
    obtain ⟨hg,hs⟩ := h
    have q : t.length ≤ 2^k := by omega
    obtain ⟨ea,ha⟩ := probe_spec t k g.a (range_mono hg.1 q)
    obtain ⟨eb,hb⟩ := probe_spec t k g.b (range_mono hg.2.1 q)
    obtain ⟨ec,hc⟩ := probe_spec t k g.c (range_mono hg.2.2 q)
    have ex : (one k t g).1 = push t g := by simp only [one,ea,eb,ec,push]
    have hx : (one k t g).2 ≤ 64*B := by simp only [one]; omega
    have hp : (push t g).length = t.length+1 := rfl
    have hi := ih (push t g) (by rwa [hp]) (by omega) (by omega)
    simp only [stages,ex,List.foldl_cons,hi.1,List.length_cons]
    rw [Nat.succ_mul _ (64*B)]
    exact ⟨trivial,by have := hi.2; omega⟩

theorem out_spec (k B : ℕ) (t : List Bool) (rs : List Ref)
    (h : ∀ r ∈ rs, r.fits t.length) (hf : t.length < 2^k) (hw : t.length+k+2 ≤ B) :
    (out k t rs).1 = rs.map (fun r => r.eval (memory t)) ∧
    (out k t rs).2 ≤ rs.length*(32*B) := by
  induction rs with
  | nil => simp [out]
  | cons r rs ih =>
    have hv := ih (fun s hs => h s (by simp [hs]))
    obtain ⟨er,hr⟩ := probe_spec t k r (range_mono (h r (by simp)) hf.le)
    simp only [out,er,hv.1,List.map_cons,List.length_cons]
    rw [Nat.succ_mul _ (32*B)]
    exact ⟨trivial,by have := hv.2; omega⟩

theorem serial_spec (k B : ℕ) (t : List Bool) (c : Circuit)
    (h : Valid t.length c) (hf : t.length+c.gates.length < 2^k)
    (hw : t.length+c.gates.length+k+2 ≤ B) :
    (serial k t c).1 = compute c t ∧
    (serial k t c).2 ≤ t.length + c.gates.length*(64*B) + c.output.length*(32*B) := by
  obtain ⟨es,hs⟩ := stages_spec k B t c.gates h.1 hf hw
  have he := fold_length c.gates t
  obtain ⟨eo,ho⟩ := out_spec k B (c.gates.foldl push t) c.output
    (by rw [he]; exact h.2) (by omega) (by omega)
  simp only [serial,es,eo,compute]
  exact ⟨trivial,by omega⟩
end Bits.Probes

namespace Bits.Probes
open FiniteWires
theorem fee {B w n : ℕ} (h : w+2 ≤ B) :
    3*w + n*(64*B) + w*(32*B) ≤ RAM.price B * (2+n) := by
  have h₁ : 64*B ≤ RAM.price B := by unfold RAM.price; nlinarith
  have h₂ : 3*w + w*(32*B) ≤ RAM.price B * 2 := by unfold RAM.price; nlinarith
  have h₃ := Nat.mul_le_mul_left n h₁
  rw [Nat.mul_comm n (RAM.price B)] at h₃
  rw [Nat.mul_add (RAM.price B)]
  omega

/-- Each arithmetic call admits a serial bit-scan evaluation from packed
references. It computes the value in the heap within the scalar tariff,
even when the cost of intermediary wire lookup is charged. -/
theorem serial_scalar {w : ℕ} {H : RAM.Heap w} {x y z : D}
    (lib : RAM.Library w) (o : Op) (a : RAM.Ptr H x) (b : RAM.Ptr H y) (c : RAM.Ptr H z)
    (p : P) (input : D) :
    let net := fetch w o (library w)
    let s := serial (addrBits w) (bitsIn w a.num b.num c.num) net
    let r := RAM.scalar lib o a b c
    s.1.length = w ∧ D.n (unpack s.1) = r.heap.names r.out.addr ∧
    s.2 ≤ RAM.price (RAM.width p w input) * r.work := by
  dsimp only
  let net := fetch w o (library w)
  let t := bitsIn w a.num b.num c.num
  let B := RAM.width p w input
  obtain ⟨hv,ht,hl,hr,he⟩ := charged_scalar lib o a b c
  have hf : 3*w + net.gates.length < 2 ^ addrBits w := by
    unfold net; rw [fetch_library]; exact scalar_fits o w
  have ho : net.output.length = w := by
    unfold net; rw [fetch_library]; exact scalar_output o w
  have hg : net.gates.length ≤ 5*(w+1)^2 := by
    unfold net; rw [fetch_library,scalar_length]; exact compile_length o w
  have hb : 3*w + net.gates.length + addrBits w + 2 ≤ B := by
    have := RAM.cap_floor p w
    unfold B RAM.width addrBits
    nlinarith
  have hlen : t.length = 3*w := ht
  obtain ⟨es,hs⟩ := serial_spec (addrBits w) B t net (by rw [hlen];exact hv)
    (by omega) (by omega)
  rw [hlen,ho] at hs
  rw [hr]
  refine ⟨?_,?_,hs.trans (fee (by omega : w+2 ≤ B))⟩
  · exact (congrArg List.length es).trans hl
  · exact (congrArg (fun l => D.n (unpack l)) es).trans he

#print axioms serial_scalar
end Bits.Probes
