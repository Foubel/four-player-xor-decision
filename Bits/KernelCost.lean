import Bits.Kernel
import Bits.Reduction
import Bits.Residue

/-!
Implementation of dense modular elimination in the uniform bounded word model.
A row is represented by its coefficient vector. Only the Euclidean remainders,
scalar quotients, the modulus and iteration counters are exact natural numbers.
-/

namespace Bits
namespace KernelCost

open Reduction (Vec row)
open Kernel (State)

variable {ι κ : Type} {g : Env ι} {h : Env κ} {m n b : ι → ℕ}

/-- The parameters shared by the inner loops. -/
structure Params (g : Env ι) (m n b : ι → ℕ) where
  hm : ∀ i, 1 < m i
  hmb : ∀ i, m i < 2 ^ b i
  hb : ∀ i, 2 * b i + 2 ≤ g.w i
  hn : ∀ i, n i ≤ g.w i
  cm : C g (fun i => D.n (m i))
  cn : C g (fun i => D.n (n i))
  cb : C g (fun i => D.n (b i))

def Params.wk (p : Params g m n b) {e : κ → ι} (s : Shift g h e) :
    Params h (fun j => m (e j)) (fun j => n (e j)) (fun j => b (e j)) where
  hm j := p.hm (e j)
  hmb j := p.hmb (e j)
  hb j := (p.hb (e j)).trans_eq (s.eq j)
  hn j := (p.hn (e j)).trans_eq (s.eq j)
  cm := p.cm.wk s
  cn := p.cn.wk s
  cb := p.cb.wk s

theorem Params.mFit (p : Params g m n b) (i : ι) : m i < 2 ^ g.w i :=
  powBound (p.hmb i) (p.hb i) le_rfl

def encP {m n : ℕ} (p : ℕ × Vec m n) : D :=
  D.p (D.n p.1) (encV p.2)

def encS {m n : ℕ} (s : State (Vec m n)) : D :=
  D.p (D.n s.1) (D.p (D.n s.2.1) (D.p (encV s.2.2.1) (encV s.2.2.2)))

/-- The outer fold consumes vectors directly, avoiding an encoding of
higher-order functions. -/
def dense {m n : ℕ} (b : ℕ) (R L : List (Vec m n)) : List (Vec m n) :=
  R.foldl (fun l r => Kernel.step b (row r) l) L

theorem dense_eq {m n : ℕ} (b : ℕ) (R L : List (Vec m n)) :
    dense b R L = Kernel.rows b (R.map row) L := by
  rw [dense,Kernel.rows,List.foldl_map]

@[simp] theorem length_dense {m n : ℕ} (b : ℕ) (R L : List (Vec m n)) :
    (dense b R L).length = L.length + R.length := by simp [dense_eq]

theorem Params.nz (p : Params g m n b) : ∀ i, NeZero (m i) :=
  fun i => ⟨(Nat.zero_lt_of_lt (p.hm i)).ne'⟩

def Params.steps (p : Params g m n b) : C g (fun i => D.n (2 * b i + 2)) := by
  let c2 := (C.one g).nadd (C.one g) (fun i => by have := g.ok i; omega)
  let cd := p.cb.nadd p.cb (fun i => by have := p.hb i; omega)
  exact (cd.nadd c2 (fun i => by have := p.hb i; omega)).congr (by intro i; rw [two_mul])

def Params.zeroV (p : Params g m n b) :
    C g (fun i => encV (0 : Vec (m i) (n i))) := by
  refine C.tab n (fun i _ => D.n (0 : ZMod (m i)).val) p.hn p.cn ?_
  intro κ h e sh x cx
  exact (C.zero h).congr (by intro j; rw [ZMod.val_zero])

/-- A quotient may equal m. Its product with a residue is still below
the width bound, and one reduction suffices. -/
def Params.scale (p : Params g m n b) (q : ι → ℕ)
    (x : (i : ι) → Vec (m i) (n i)) (hq : ∀ i, q i ≤ m i)
    (cq : C g (fun i => D.n (q i))) (cx : C g (fun i => encV (x i))) :
    C g (fun i => encV (q i • x i)) := by
  refine C.tab n (fun i j => D.n ((q i • x i) j).val) p.hn p.cn ?_
  intro κ h e sh j cj
  let pc := p.wk sh
  letI := pc.nz
  exact C.zscale (fun i => m (e i)) (fun i => b (e i)) (fun i => q (e i))
    (fun i => x (e i) (j i)) pc.hmb pc.hb (fun i => hq (e i)) pc.cm (cq.wk sh)
    (C.getV (fun i => x (e i)) j pc.hn (cx.wk sh) cj)

def Params.dot (p : Params g m n b) (r x : (i : ι) → Vec (m i) (n i))
    (cr : C g (fun i => encV (r i))) (cx : C g (fun i => encV (x i))) :
    C g (fun i => D.n (row (r i) (x i)).val) := by
  letI := p.nz
  exact C.dot m n b x r p.hmb p.hb p.hn p.cm p.cn cx cr

/-- Compute x - q y coordinate by coordinate. In particular a quotient
involving a dot product is evaluated just once, before tabulation. -/
def Params.subtractMultiple (p : Params g m n b) (q : ι → ℕ)
    (x y : (i : ι) → Vec (m i) (n i)) (hq : ∀ i, q i ≤ m i)
    (cq : C g (fun i => D.n (q i))) (cx : C g (fun i => encV (x i)))
    (cy : C g (fun i => encV (y i))) :
    C g (fun i => encV (x i - q i • y i)) := by
  refine cq.share ?_
  intro κ h e sh cq'
  let pc := p.wk sh
  refine C.tab (fun i => n (e i))
    (fun i j => D.n ((x (e i) - q (e i) • y (e i)) j).val) pc.hn pc.cn ?_
  intro τ env u tr j cj
  let pp := pc.wk tr
  letI := pp.nz
  let f := fun i => e (u i)
  let xa := fun i => x (f i) (j i)
  let ya := fun i => y (f i) (j i)
  let q' := fun i => q (f i)
  let cxa := C.getV (fun i => x (f i)) j pp.hn ((cx.wk sh).wk tr) cj
  let cya := C.getV (fun i => y (f i)) j pp.hn ((cy.wk sh).wk tr) cj
  let cprod := C.zscale (fun i => m (f i)) (fun i => b (f i)) q' ya
    pp.hmb pp.hb (fun i => hq (f i)) pp.cm (cq'.wk tr) cya
  exact C.zsub (fun i => m (f i)) (fun i => b (f i)) xa
    (fun i => q' i • ya i) pp.hmb pp.hb pp.cm cxa cprod

private theorem enc_tick {m n : ℕ} (s : State (Vec m n)) :
    (if s.2.1 = 0 then encS s else
      D.p (D.n s.2.1) (D.p (D.n (s.1 % s.2.1))
        (D.p (encV s.2.2.2) (encV (s.2.2.1 - (s.1 / s.2.1) • s.2.2.2))))) =
    encS (Kernel.tick s) := by
  rcases s with ⟨d,a,y,x⟩
  by_cases ha : a = 0 <;> simp [Kernel.tick,ha,encS]

def Params.tick (p : Params g m n b) (s : (i : ι) → State (Vec (m i) (n i)))
    (hs : ∀ i, (s i).1 ≤ m i ∧ (s i).2.1 ≤ m i)
    (cs : C g (fun i => encS (s i))) :
    C g (fun i => encS (Kernel.tick (s i))) := by
  let d := fun i => (s i).1
  let a := fun i => (s i).2.1
  let y := fun i => (s i).2.2.1
  let x := fun i => (s i).2.2.2
  let cd : C g (fun i => D.n (d i)) := cs.fst
  let ca : C g (fun i => D.n (a i)) := cs.snd.fst
  let cy : C g (fun i => encV (y i)) := cs.snd.snd.fst
  let cx : C g (fun i => encV (x i)) := cs.snd.snd.snd
  have hd : ∀ i, d i < 2 ^ g.w i := fun i => (hs i).1.trans_lt (p.mFit i)
  have ha : ∀ i, a i < 2 ^ g.w i := fun i => (hs i).2.trans_lt (p.mFit i)
  let cq := cd.ndiv ca hd ha
  let cr := cd.nmod ca hd ha
  let cz := p.subtractMultiple (fun i => d i / a i) y x
    (fun i => (Nat.div_le_self _ _).trans (hs i).1) cq cy cx
  refine (ca.sel cs (ca.pair (cr.pair (cx.pair cz)))).congr ?_
  intro i
  exact enc_tick (s i)

def Params.euclid (p : Params g m n b) (z : (i : ι) → State (Vec (m i) (n i)))
    (hz : ∀ i, (z i).1 ≤ m i ∧ (z i).2.1 ≤ m i)
    (cz : C g (fun i => encS (z i))) :
    C g (fun i => encS (Kernel.tick^[2 * b i + 2] (z i))) := by
  refine C.iter (A := fun i => State (Vec (m i) (n i))) (k := fun i => 2 * b i + 2)
    (fun _ => encS) z (fun _ => Kernel.tick) p.hb p.steps cz ?_
  intro κ h e sh u hu cs
  exact (p.wk sh).tick (fun i => Kernel.tick^[u i] (z (e i)))
    (fun i => Kernel.iterate_bounds (u i) _ (hz (e i)).1 (hz (e i)).2) cs

def Params.update (p : Params g m n b) (r : (i : ι) → Vec (m i) (n i))
    (v : (i : ι) → ℕ × Vec (m i) (n i)) (x : (i : ι) → Vec (m i) (n i))
    (hv : ∀ i, (v i).1 ≤ m i) (cr : C g (fun i => encV (r i)))
    (cv : C g (fun i => encP (v i))) (cx : C g (fun i => encV (x i))) :
    C g (fun i => encP (Kernel.update (b i) (row (r i)) (v i) (x i))) := by
  letI := p.nz
  let z := fun i => ((v i).1,(row (r i) (x i)).val,(v i).2,x i)
  let ca := p.dot r x cr cx
  let cz := cv.fst.pair (ca.pair (cv.snd.pair cx))
  let cs := p.euclid z (fun i => ⟨hv i,(ZMod.val_lt _).le⟩) cz
  refine cs.share ?_
  intro κ h e sh c
  exact c.fst.pair c.snd.snd.fst

def Params.pivot (p : Params g m n b) (r : (i : ι) → Vec (m i) (n i))
    (L : (i : ι) → List (Vec (m i) (n i))) (hl : ∀ i, (L i).length ≤ g.w i)
    (cr : C g (fun i => encV (r i))) (cl : C g (fun i => encL encV (L i))) :
    C g (fun i => encP (Kernel.pivot (b i) (row (r i)) (L i))) := by
  letI := p.nz
  refine C.foldL (A := fun i => Vec (m i) (n i)) (B := fun i => ℕ × Vec (m i) (n i))
    (fun _ => encV) (fun _ => encP) L (fun i => (m i,0))
    (fun i => Kernel.update (b i) (row (r i))) hl cl (p.cm.pair p.zeroV) ?_
  intro κ h e sh u x hu cv cx
  exact (p.wk sh).update (fun j => r (e j))
    (fun j => Kernel.pivot (b (e j)) (row (r (e j))) (u j)) x
    (fun j => (Kernel.pivot_bounds (p.hmb (e j)) _ (u j)).2)
    (cr.wk sh) cv cx

def Params.project (p : Params g m n b) (r : (i : ι) → Vec (m i) (n i))
    (v : (i : ι) → ℕ × Vec (m i) (n i)) (x : (i : ι) → Vec (m i) (n i))
    (hv : ∀ i, (v i).1 ≤ m i) (cr : C g (fun i => encV (r i)))
    (cv : C g (fun i => encP (v i))) (cx : C g (fun i => encV (x i))) :
    C g (fun i => encV (Kernel.project (row (r i)) (v i) (x i))) := by
  letI := p.nz
  let a := fun i => (row (r i) (x i)).val
  have ha : ∀ i, a i < m i := fun i => ZMod.val_lt _
  let cq := (p.dot r x cr cx).ndiv cv.fst (fun i => (ha i).trans (p.mFit i))
    (fun i => (hv i).trans_lt (p.mFit i))
  exact p.subtractMultiple (fun i => a i / (v i).1) x (fun i => (v i).2)
    (fun i => (Nat.div_le_self _ _).trans (ha i).le) cq cx cv.snd

def Params.period (p : Params g m n b) (v : (i : ι) → ℕ × Vec (m i) (n i))
    (hv : ∀ i, (v i).1 ≤ m i) (cv : C g (fun i => encP (v i))) :
    C g (fun i => encV ((m i / (v i).1) • (v i).2)) := by
  let cq := p.cm.ndiv cv.fst p.mFit (fun i => (hv i).trans_lt (p.mFit i))
  refine cq.share ?_
  intro κ h e sh cq'
  exact (p.wk sh).scale (fun j => m (e j) / (v (e j)).1) (fun j => (v (e j)).2)
    (fun _ => Nat.div_le_self _ _) cq' (cv.snd.wk sh)

def Params.finish (p : Params g m n b) (r : (i : ι) → Vec (m i) (n i))
    (L : (i : ι) → List (Vec (m i) (n i))) (v : (i : ι) → ℕ × Vec (m i) (n i))
    (hl : ∀ i, (L i).length ≤ g.w i) (hv : ∀ i, (v i).1 ≤ m i)
    (cr : C g (fun i => encV (r i))) (cl : C g (fun i => encL encV (L i)))
    (cv : C g (fun i => encP (v i))) :
    C g (fun i => encL encV ((L i).map (Kernel.project (row (r i)) (v i)) ++
      [(m i / (v i).1) • (v i).2])) := by
  let f := fun i => Kernel.project (row (r i)) (v i)
  refine C.catL (A := fun i => Vec (m i) (n i)) (fun _ => encV)
    (fun i => (L i).map (f i)) (fun i => [(m i / (v i).1) • (v i).2])
    (fun i => by rw [List.length_map]; exact hl i)
    (fun i => by change 1 ≤ g.w i; have := g.ok i; omega) ?_
    (p.period v hv cv).single
  refine C.mapL (A := fun i => Vec (m i) (n i)) (B := fun i => Vec (m i) (n i))
    (fun _ => encV) (fun _ => encV) L f hl cl ?_
  intro κ h e sh x hx cx
  exact (p.wk sh).project (fun j => r (e j)) (fun j => v (e j)) x
    (fun j => hv (e j)) (cr.wk sh) (cv.wk sh) cx

/-- Materialize one pivot for the whole input list. -/
def Params.step (p : Params g m n b) (r : (i : ι) → Vec (m i) (n i))
    (L : (i : ι) → List (Vec (m i) (n i))) (hl : ∀ i, (L i).length ≤ g.w i)
    (cr : C g (fun i => encV (r i))) (cl : C g (fun i => encL encV (L i))) :
    C g (fun i => encL encV (Kernel.step (b i) (row (r i)) (L i))) := by
  letI := p.nz
  refine (p.pivot r L hl cr cl).share ?_
  intro κ h e sh cv
  exact (p.wk sh).finish (fun j => r (e j)) (fun j => L (e j))
    (fun j => Kernel.pivot (b (e j)) (row (r (e j))) (L (e j)))
    (fun j => (hl (e j)).trans_eq (sh.eq j))
    (fun j => (Kernel.pivot_bounds (p.hmb (e j)) _ _).2)
    (cr.wk sh) (cl.wk sh) cv

/-- At every proper prefix of R the current list has room for one more
generator. This also guarantees that no input is truncated by the fold. -/
def Params.solve (p : Params g m n b) (R L : (i : ι) → List (Vec (m i) (n i)))
    (hlen : ∀ i, (R i).length + (L i).length ≤ g.w i)
    (cr : C g (fun i => encL encV (R i))) (cl : C g (fun i => encL encV (L i))) :
    C g (fun i => encL encV (dense (b i) (R i) (L i))) := by
  refine C.foldL (A := fun i => Vec (m i) (n i)) (B := fun i => List (Vec (m i) (n i)))
    (fun _ => encV) (fun _ => encL encV) R L (fun i l r => Kernel.step (b i) (row r) l)
    (fun i => by have := hlen i; omega) cr cl ?_
  intro κ h e sh u x hu cy cx
  have bound : ∀ j, (dense (b (e j)) (u j) (L (e j))).length < h.w j := by
    intro j
    rw [length_dense,← sh.eq]
    have h₁ := (hu j).length_le
    rw [List.length_append,List.length_singleton] at h₁
    have := hlen (e j)
    omega
  exact (p.wk sh).step x (fun j => dense (b (e j)) (u j) (L (e j)))
    (fun j => (bound j).le) cx cy

end KernelCost

/-- A single bounded program computes all the rows in a family of dense
modular systems, using only encoded words, pairs and arrays. -/
def costRows {ι : Type} {g : Env ι} {m n b : ι → ℕ} [∀ i, NeZero (m i)]
    (hm : ∀ i, 1 < m i) (hmb : ∀ i, m i < 2 ^ b i)
    (hb : ∀ i, 2 * b i + 2 ≤ g.w i) (hn : ∀ i, n i ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cn : C g (fun i => D.n (n i)))
    (cb : C g (fun i => D.n (b i)))
    (R L : (i : ι) → List (Fin (n i) → ZMod (m i)))
    (hlen : ∀ i, (R i).length + (L i).length ≤ g.w i)
    (cr : C g (fun i => encL encV (R i))) (cl : C g (fun i => encL encV (L i))) :
    C g (fun i => encL encV (Kernel.rows (b i) ((R i).map Reduction.row) (L i))) := by
  let p : KernelCost.Params g m n b := ⟨hm,hmb,hb,hn,cm,cn,cb⟩
  exact (p.solve R L hlen cr cl).congr (by intro i; rw [KernelCost.dense_eq])

#print axioms costRows
end Bits

namespace Bits.KernelCost
open Reduction (Vec row)
open Xor4.Eliminate (lattice)

/-- A bounded dense system, for instantiating the compiler without an
ambient program. The fields other than m, n, b, R and L do not occur in the input array. -/
structure System where
  w : ℕ
  m : ℕ
  n : ℕ
  b : ℕ
  R : List (Vec m n)
  L : List (Vec m n)
  hw : 8 ≤ w
  hm : 1 < m
  hmb : m < 2 ^ b
  hb : 2 * b + 2 ≤ w
  hn : n ≤ w
  hlen : R.length + L.length ≤ w

def encode {m n : ℕ} (b : ℕ) (R L : List (Vec m n)) : D :=
  D.p (D.p (D.n m) (D.p (D.n n) (D.n b))) (D.p (encL encV R) (encL encV L))

private def sysEnv : Env System :=
  ⟨System.w,fun s => encode s.b s.R s.L,System.hw⟩

private def compiled : C sysEnv (fun s => encL encV (Kernel.rows s.b (s.R.map row) s.L)) := by
  letI : ∀ s : System, NeZero s.m := fun s => ⟨(Nat.zero_lt_of_lt s.hm).ne'⟩
  let c : C sysEnv (fun s => D.p (D.p (D.n s.m) (D.p (D.n s.n) (D.n s.b)))
    (D.p (encL encV s.R) (encL encV s.L))) := C.input sysEnv
  exact costRows (m := System.m) (n := System.n) (b := System.b) System.hm System.hmb
    System.hb System.hn c.fst.fst c.fst.snd.fst c.fst.snd.snd System.R System.L
    System.hlen c.snd.fst c.snd.snd

/-- Fixed syntax, independent of all dimensions and of the modulus. -/
def program : P := compiled.code

theorem program_spec (s : System) :
    program.run s.w (encode s.b s.R s.L) =
      encL encV (Kernel.rows s.b (s.R.map row) s.L) := compiled.spec s

theorem program_correct (s : System) :
    ∃ S : List (Vec s.m s.n), program.run s.w (encode s.b s.R s.L) = encL encV S ∧
      S.length = s.L.length + s.R.length ∧
      ∀ x, x ∈ lattice S ↔ x ∈ lattice s.L ∧ ∀ r ∈ s.R, row r x = 0 := by
  let : NeZero s.m := ⟨(Nat.zero_lt_of_lt s.hm).ne'⟩
  refine ⟨_,program_spec s,by simp,?_⟩
  intro x
  rw [Kernel.rows_spec s.hmb]
  simp

#print axioms program_correct

end Bits.KernelCost
