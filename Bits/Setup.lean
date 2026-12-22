import Bits.Bounds
import Bits.CheckInput
import Bits.Matrix

/-! A closed preprocessing program over a single bit array. -/
namespace Bits.Wire
namespace Setup
variable {ι : Type} {g : Env ι}

def env : Env Game where
  w s := width s.size
  mem s := input s.wire
  ok _ := width_ok _

def two (g : Env ι) : C g (fun _ => D.n 2) :=
  C.nadd (C.one g) (C.one g) (fun i => by have := g.ok i; omega)
def four (g : Env ι) : C g (fun _ => D.n 4) :=
  C.nadd (two g) (two g) (fun i => by have := g.ok i; omega)
def five (g : Env ι) : C g (fun _ => D.n 5) :=
  C.nadd (four g) (C.one g) (fun i => by have := g.ok i; omega)

def cK : C env (fun s => D.n s.k) :=
  (counter (g := env) Game.wire (fun s => fits s.size) (C.input env)).congr
    (fun s => congrArg D.n (CheckInput.k_wire s))

def cN : C env (fun s => D.n s.n) :=
  (CheckInput.countN Game.wire (fun _ => rfl) (C.input env)).congr
    (fun s => congrArg D.n (CheckInput.n_wire s))

def cField (s : ι → Game) (hw : ∀ i, width (s i).size = g.w i)
    (cl : C g (fun i => input (s i).wire)) (u : ι → ℕ)
    (hu : ∀ i, u i < 5*(s i).n+1) (cu : C g (fun i => D.n (u i))) :
    C g (fun i => D.n ((s i).field (u i))) :=
  (CheckInput.getField (fun i => (s i).wire) hw cl
    (fun i => ((CheckInput.valid_parts _).mp (CheckInput.valid_wire _)).1)
    u (fun i => by rw [CheckInput.n_wire]; exact Nat.le_of_lt_succ (hu i)) cu).congr
      (fun i => congrArg D.n (CheckInput.value_wire _ _ (hu i)))

def cR : C env (fun s => D.n s.r) :=
  (cField id (fun _ => rfl) (C.input env) (fun _ => 0) (by intro; omega)
    (C.zero env)).congr (by intro s; simp [Game.field])

def cEntry (s : ι → Game) (hw : ∀ i, width (s i).size = g.w i)
    (cl : C g (fun i => input (s i).wire)) (e : ∀ i, Fin (s i).n) (j : ι → ℕ)
    (hj : ∀ i, j i ≤ 4) (ce : C g (fun i => D.n (e i).val)) (cj : C g (fun i => D.n (j i))) :
    C g (fun i => D.n ((s i).field (5*(e i).val+j i+1))) := by
  let u i := 5*(e i).val+j i+1
  have hu (i : ι) : u i < 5*(s i).n+1 := by
    unfold u; have := (e i).isLt; have := hj i; omega
  have hw' (i : ι) : 5*(e i).val+j i+1 ≤ g.w i :=
    (hu i).le.trans ((s i).nw.trans_eq (hw i))
  let p := C.bin .mul (five g) ce
    (fun i => small (by have := g.ok i; omega))
    (fun i => small (by have := hw' i; omega))
    (fun i => small (by simp only [Op.eval]; have := hw' i; omega))
  let c := C.nadd p cj (fun i => by simp only [Op.eval]; have := hw' i; omega)
  exact cField s hw cl u hu (C.nadd c (C.one g) hw')

def cQ : C env (fun s => Matrix.encQ s.q) := by
  refine C.tab (fun _ => 4) (fun s i =>
    D.a (List.ofFn fun e : Fin s.n => D.n (s.q i e).val))
    (fun s => by have := env.ok s; omega) (four env) ?_
  intro κ h p sp i ci
  refine C.tab (fun j => (p j).n) (fun j e => D.n ((p j).q (i j) e).val)
    (fun j => le_trans (by have := (p j).nw; omega : (p j).n ≤ width (p j).size)
      (sp.eq j).le) (cN.wk sp) ?_
  intro τ h' q sq e ce
  exact (cEntry (fun j => p (q j)) (fun j => (sp.eq _).trans (sq.eq j))
    (((C.input env).wk sp).wk sq) e (fun j => (i (q j)).val)
    (fun j => (i _).isLt.le) ce (ci.wk sq)).congr
      (fun j => congrArg D.n ((p (q j)).field_q (i (q j)) (e j)))

def cT : C env (fun s => encV s.t) := by
  refine C.tab Game.n (fun s e => D.n (s.t e).val)
    (fun s => by change s.n ≤ width s.size; have := s.nw; omega) cN ?_
  intro κ h p sp e ce
  exact (cEntry p sp.eq ((C.input env).wk sp) e (fun _ => 4) (by simp) ce (four h)).congr
    (fun j => congrArg D.n ((p j).field_t (e j)))

def cExpo : C env (fun s => D.n s.expo) := by
  have hn (s : Game) : s.n+1 ≤ env.w s := by
    change s.n+1 ≤ width s.size; have := s.nw; omega
  have hm (s : Game) : (s.n+1)*s.n ≤ env.w s := by
    change _ ≤ width s.size
    rw [Nat.add_mul,one_mul]; have := s.area; omega
  let a := C.nadd cN (C.one env) hn
  let m := C.bin .mul a cN (fun s => small (hn s)) (fun s => small (by have := hn s; omega))
    (fun s => small (hm s))
  let d := C.ndiv m (two env) (fun s => small (hm s))
    (fun s => small (by have := env.ok s; omega))
  exact (C.nadd d (C.one env) (fun s => by
    change ((s.n+1)*s.n)/2+1 ≤ _; rw [← s.expo_formula]; exact s.expoW)).congr
      (fun s => congrArg D.n s.expo_formula.symm)

def cB : C env (fun s => D.n s.b) := by
  have hk (s : Game) : 1+s.k ≤ env.w s := by rw [add_comm]; exact s.kw
  have hb (s : Game) : (1+s.k)*s.expo+1 ≤ env.w s := by
    change s.b ≤ width s.size; have := s.hb; omega
  let a := C.nadd (C.one env) cK hk
  let d := C.bin .mul a cExpo (fun s => small (hk s)) (fun s => small s.expoW)
    (fun s => small (by simp only [Op.eval]; have := hb s; omega))
  exact C.nadd d (C.one env) hb

theorem iterPow (a i : ℕ) : (fun x : ℕ => x*a)^[i] 1 = a^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',pow_succ,ih]

theorem powFits (s : Game) {i : ℕ} (hi : i ≤ s.expo) : (2*s.r)^i < 2^env.w s :=
  (Nat.pow_le_pow_right (by have := s.hr; omega : 0 < 2*s.r) hi).trans_lt s.mw

def cM : C env (fun s => D.n s.m) := by
  have h (s : Game) : 2*s.r < 2^env.w s := s.lower.trans_lt s.mw
  let a := C.bin .mul (two env) cR (fun s => small (by have := env.ok s; omega))
    (fun s => s.rwid) h
  let v := C.iter (k := Game.expo) (fun _ => D.n) (fun _ => 1)
    (fun s x => x*(2*s.r)) Game.expoW cExpo (C.one env) (by
      intro κ g e sh u hu cx
      refine C.bin .mul cx (a.wk sh) ?_ ?_ ?_
      · intro j; rw [iterPow, ← sh.eq]; exact powFits (e j) (hu j).le
      · intro j; rw [← sh.eq]; exact h _
      · intro j
        change ((fun x : ℕ => x*(2*(e j).r))^[u j] 1) * (2*(e j).r) < _
        rw [iterPow,← pow_succ, ← sh.eq]
        exact powFits _ (hu j))
  exact v.congr (fun s => congrArg D.n (iterPow _ _))

def encoded (s : Game) := D.p (.n s.n) (.p (.n s.b) (.p (.n s.r)
    (.p (.n s.m) (.p (Matrix.encQ s.q) (encV s.t)))))
def setup : C env encoded :=
  cN.pair (cB.pair (cR.pair (cM.pair (cQ.pair cT))))

end Setup
end Bits.Wire
