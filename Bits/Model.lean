import Bits.Ops

namespace Bits
inductive D where
  | n : ℕ → D
  | p : D → D → D
  | a : List D → D
def D.num : D → ℕ | .n x => x | _ => 0
def D.fst : D → D | .p x _ => x | _ => .n 0
def D.snd : D → D | .p _ y => y | _ => .n 0
def D.arr : D → List D | .a l => l | _ => []
def encL {α : Type} (f : α → D) (l : List α) := D.a (l.map f)
def encV {m n : ℕ} (x : Fin n → ZMod m) := D.a (List.ofFn fun i => D.n (x i).val)

inductive P where
  | var | zero | one
  | pair (x y : P)
  | left (x : P) | right (x : P)
  | calc (op : Op) (x y z : P)
  | idx (x i : P) | len (x : P)
  | tab (k body : P) | map (xs body : P)
  | fold (xs init body : P) | iter (k init body : P)
  | cat (x y : P) | single (x : P) | flat (x : P)
  | share (x body : P)
  | comp (x body : P)
  | choose (x y z : P)
  deriving Repr

def digit (w : ℕ) (x : D) := x.num % 2^w
def machine (w : ℕ) (o : Op) (x y z : D) :=
  D.n (o.eval (digit w x) (digit w y) (digit w z) % 2^w)
def P.run (w : ℕ) : P → D → D
  | .var, v => v
  | .zero, _ => .n 0
  | .one, _ => .n 1
  | .pair x y, v => .p (run w x v) (run w y v)
  | .left x, v => (run w x v).fst
  | .right x, v => (run w x v).snd
  | .calc o x y z, v => machine w o (run w x v) (run w y v) (run w z v)
  | .idx x i, v => ((run w x v).arr[min (run w i v).num w]?).getD (.n 0)
  | .len x, v => .n (min (run w x v).arr.length w)
  | .tab k body, v => .a (List.ofFn fun i : Fin (min (run w k v).num w) =>
      run w body (.p v (.n i.val)))
  | .map xs body, v => .a (((run w xs v).arr.take w).map fun x => run w body (.p v x))
  | .fold xs init body, v => ((run w xs v).arr.take w).foldl
      (fun z x => run w body (.p v (.p z x))) (run w init v)
  | .iter k init body, v =>
      (fun z => run w body (.p v z))^[min (run w k v).num w] (run w init v)
  | .cat x y, v => .a (((run w x v).arr.take w) ++ ((run w y v).arr.take w))
  | .single x, v => .a [run w x v]
  | .flat x, v => .a (((run w x v).arr.take w).flatMap fun y => y.arr.take w)
  | .share x body, v => run w body (.p v (run w x v))
  | .comp x body, v => run w body (run w x v)
  | .choose x y z, v => if (run w x v).num = 0 then run w y v else run w z v

structure Env (ι : Type) where
  w : ι → ℕ
  mem : ι → D
  ok : ∀ i, 8 ≤ w i
structure C {ι : Type} (g : Env ι) (f : ι → D) where
  code : P
  spec : ∀ i, code.run (g.w i) (g.mem i) = f i

variable {ι κ : Type} {g : Env ι} {h : Env κ} {u v t : ι → D}
structure Shift (g : Env ι) (h : Env κ) (e : κ → ι) where
  eq : ∀ j, g.w (e j) = h.w j
  src : C h (fun j => g.mem (e j))

def C.wk (x : C g u) {e : κ → ι} (s : Shift g h e) : C h (fun j => u (e j)) :=
  ⟨.comp s.src.code x.code, by
    intro j
    rw [P.run,s.src.spec,← s.eq,x.spec]⟩

def C.congr (x : C g u) (e : ∀ i, u i = v i) : C g v :=
  ⟨x.code,fun i => (x.spec i).trans (e i)⟩
def C.input (g : Env ι) : C g g.mem := ⟨.var,fun _ => rfl⟩
def C.pair (x : C g u) (y : C g v) : C g (fun i => D.p (u i) (v i)) :=
  ⟨.pair x.code y.code,fun i => by rw [P.run,x.spec,y.spec]⟩
def C.fst (x : C g (fun i => D.p (u i) (v i))) : C g u :=
  ⟨.left x.code,fun i => by rw [P.run,x.spec];rfl⟩
def C.snd (x : C g (fun i => D.p (u i) (v i))) : C g v :=
  ⟨.right x.code,fun i => by rw [P.run,x.spec];rfl⟩
def C.zero (g : Env ι) : C g (fun _ => D.n 0) := ⟨.zero,fun _ => rfl⟩
def C.one (g : Env ι) : C g (fun _ => D.n 1) := ⟨.one,fun _ => rfl⟩

def Env.ext (g : Env ι) (e : κ → ι) (z : κ → D) : Env κ where
  w j := g.w (e j)
  mem j := D.p (g.mem (e j)) (z j)
  ok _ := g.ok _
def Env.shift (g : Env ι) (e : κ → ι) (z : κ → D) : Shift g (g.ext e z) e :=
  ⟨fun _ => rfl, ⟨.left .var, fun _ => rfl⟩⟩
def Env.last (g : Env ι) (e : κ → ι) (z : κ → D) : C (g.ext e z) z :=
  ⟨.right .var, fun _ => rfl⟩

def C.share (x : C g u)
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      C h (fun j => u (e j)) → C h (fun j => v (e j))) : C g v :=
  let b := step id (g.shift id u) (g.last id u)
  ⟨.share x.code b.code,fun i => by rw [P.run,x.spec];exact b.spec i⟩
end Bits
