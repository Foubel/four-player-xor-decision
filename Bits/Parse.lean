import Bits.Wire
namespace Bits.Wire
variable {ι : Type} {g : Env ι}
def bit (x : Bool) : D := .n x.toNat
def input (l : List Bool) := encL bit l
def width (s : ℕ) := 8 * (s+2)^2
def count (l : List Bool) := (l.foldl countStep (0,true)).1
def encState (p : ℕ × Bool) := D.p (.n p.1) (bit p.2)
def counter (l : ι → List Bool) (hl : ∀ i, (l i).length ≤ g.w i)
    (c : C g (fun i => input (l i))) : C g (fun i => D.n (count (l i))) := by
  let code := C.foldL (fun _ => bit) (fun _ => encState) l (fun _ => (0,true))
    (fun _ => countStep) hl c ((C.zero g).pair (C.one g)) (by
      intro κ h e sh u x hu cp cx
      let p := fun j => (u j).foldl countStep (0,true)
      let ca : C h (fun j => D.n (p j).1) := cp.fst
      let cb : C h (fun j => D.n (p j).2.toNat) := cp.snd
      let ca' := ca.nadd (C.one h) (by
        intro j
        have H := (hu j).length_le
        rw [List.length_append,List.length_singleton] at H
        exact (Nat.add_le_add_right (counted (u j)) 1).trans
          (H.trans ((hl (e j)).trans_eq (sh.eq j))))
      let cc := C.sel (x := fun j => (x j).toNat) cx (ca.pair (C.zero h)) (ca'.pair (C.one h))
      exact (cb.sel cp cc).congr (by
        intro j
        change (if (p j).2.toNat = 0 then encState (p j) else if (x j).toNat = 0 then
          D.p (.n (p j).1) (.n 0) else D.p (.n ((p j).1 + 1)) (.n 1)) =
          encState (countStep (p j) (x j))
        generalize p j = z
        rcases z with ⟨v,a⟩
        cases a <;> cases x j <;> rfl))
  exact code.fst

def arrayLength (l : ι → List Bool) (hl : ∀ i, (l i).length ≤ g.w i)
    (c : C g (fun i => input (l i))) : C g (fun i => D.n (l i).length) :=
  ⟨.len c.code,fun i => by simp [P.run,c.spec,input,encL,D.arr,min_eq_left (hl i)]⟩

def decoder (l : ι → List Bool) (hl : ∀ i, (l i).length ≤ g.w i)
    (c : C g (fun i => input (l i))) : C g (fun i => D.n (decode (l i))) := by
  refine C.foldL (fun _ => bit) (fun _ => D.n) l (fun _ => 0)
    (fun _ => feed) hl c (C.zero g) ?_
  intro κ h e sh u x hu cp cx
  have fit (j : κ) : feed (decode (u j)) (x j) < 2 ^ h.w j := by
    have H := decode_lt (u j ++ [x j])
    rw [decode,List.foldl_append,List.foldl_cons,List.foldl_nil] at H
    exact H.trans_le (Nat.pow_le_pow_right (by decide)
      ((hu j).length_le.trans ((hl (e j)).trans_eq (sh.eq j))))
  have sum (j : κ) : decode (u j)+decode (u j) < 2 ^ h.w j :=
    (Nat.le_add_right _ _).trans_lt (fit j)
  have f (j : κ) := (Nat.le_add_right _ _).trans_lt (sum j)
  let d : C h (fun j => D.n (decode (u j)+decode (u j))) := C.bin .add cp cp f f sum
  exact C.bin (y := fun j => (x j).toNat) .add d cx sum
    (fun j => (Nat.le_add_left _ _).trans_lt (fit j)) fit


def indexBits (l : ι → List Bool) (j : ι → ℕ) (hl : ∀ i, (l i).length ≤ g.w i)
    (hj : ∀ i, j i < (l i).length)
    (cl : C g (fun i => input (l i))) (cj : C g (fun i => D.n (j i))) :
    C g (fun i => bit ((l i)[j i]'(hj i))) := by
  refine ⟨.idx cl.code cj.code,fun i => ?_⟩
  have eq := (hj i).le.trans (hl i)
  simp [P.run,cl.spec,cj.spec,D.arr,D.num,input,encL,min_eq_left eq,hj i]

def takeBits (l : List Bool) (start k : ℕ) :=
  List.ofFn fun i : Fin k => (l[start+i.val]?).getD false
def read (l : List Bool) (start k : ℕ) := decode (takeBits l start k)
def reader (l : ι → List Bool) (start k : ι → ℕ) (hl : ∀ i, (l i).length ≤ g.w i)
    (hs : ∀ i, start i + k i ≤ (l i).length) (cl : C g (fun i => input (l i)))
    (cs : C g (fun i => D.n (start i))) (ck : C g (fun i => D.n (k i))) :
    C g (fun i => D.n (read (l i) (start i) (k i))) := by
  have hk : ∀ i,k i ≤ g.w i := fun i =>
    (Nat.le_add_left _ _).trans ((hs i).trans (hl i))
  refine decoder (fun i => takeBits (l i) (start i) (k i))
    (fun i => by simpa [takeBits] using hk i) ?_
  let t := fun i (j : Fin (k i)) => bit (((l i)[start i+j.val]?).getD false)
  suffices c : C g (fun i => D.a (List.ofFn (t i))) by
    exact c.congr (by intro i; simp only [input,takeBits,encL,List.map_ofFn];rfl)
  apply C.tab k t hk ck
  intro κ h e sh x cx
  have H (j : κ) : start (e j)+(x j).val < (l (e j)).length :=
    (Nat.add_lt_add_left (x j).isLt _).trans_le (hs _)
  have L (j : κ) := (hl (e j)).trans_eq (sh.eq j)
  let c := (cs.wk sh).nadd cx (fun j => (H j).le.trans (L j))
  exact (indexBits (fun j => l (e j)) (fun j => start (e j)+(x j).val) L H
    (cl.wk sh) c).congr (by intro j; simp [t,H j])

theorem read_field (k i : ℕ) (fs : List ℕ) (hi : i < fs.length)
    (hf : fs[i] < 2 ^ k) : read (frame k fs) (k+1+i*k) k = fs[i] := by
  have eq : takeBits (frame k fs) (k+1+i*k) k = put k fs[i] := by
    apply List.ext_getElem
    · simp [takeBits]
    intro j h h'
    have h₁ : j < k := by simpa using h'
    simp only [takeBits,List.getElem_ofFn,add_assoc (k+1),frame_at k i j fs hi h₁,List.getElem?_eq_getElem h',Option.getD_some]
  exact (congrArg decode eq).trans (decode_put k _ hf)
end Bits.Wire
