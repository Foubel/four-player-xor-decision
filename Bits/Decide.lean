import Bits.Finish

namespace Bits.Wire
open Reduction (Vec Col row units firstRows firstKernel secondRows secondKernel columns phaseRow)
open Bits.Matrix (matrix1 matrix2 phase cols encQ encCol Params)
open Xor4 Xor4.Quantum Xor4.Communication
namespace Game

def answer (s : Game) := Reduction.run (solver s.m s.b) s.q s.t

theorem answer_eq (s : Game) : s.answer = Modular.viaModulus s.q s.t :=
  Reduction.run_eq (solver s.m s.b) (solver_correct s.mb) s.divides s.q s.t

theorem decision (s : Game) (p : Fin s.n → ℝ) (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) :
    (s.answer = Algorithm.runGame s.q s.t) ∧
    (s.answer = true ↔ commutingValue s.q s.t p = 1) ∧
    (s.answer = true ↔ TensorPerfect s.q s.t) ∧
    (s.answer = true ↔ LatticeTest s.q s.t) ∧
    (s.answer = true ↔ Interactive s.q s.t) := by
  rw [answer_eq]; exact Modular.computed _ _ _ hp ht

def fstK (s : Game) := firstKernel (solver s.m s.b) s.q
def cs (s : Game) := cols s.q s.t s.fstK
theorem fLen (s : Game) : s.fstK.length = 5*s.n := first_size _ _ _
theorem cLen (s : Game) : s.cs.length = 5*s.n+s.n*s.n := by
  change (cols s.q s.t s.fstK).length = _
  rw [Matrix.length_cols,s.fLen]

theorem qFit (s : Game) (i : Fin 4) (e : Fin s.n) :
    (s.q i e).val < 2 ^ width s.size :=
  (s.hq _ _).trans_le (Nat.pow_le_pow_right (by decide) (by have := s.kw; omega))
theorem tFit (s : Game) (e : Fin s.n) : (s.t e).val < s.m :=
  (ZMod.val_lt _).trans_le (by have := s.lower; omega)

end Game
namespace Impl
def env : Env Game where
  w s := width s.size
  mem := Setup.encoded
  ok _ := width_ok _

def dataCode : C env (fun s => D.p (.n s.n) (.p (.n s.b) (.p (.n s.r)
    (.p (.n s.m) (.p (Matrix.encQ s.q) (encV s.t)))))) := C.input env
def par : Params env Game.m Game.n Game.b where
  hm := Game.hm
  hmb := Game.mb
  hb := Game.hb
  hn s := by change _ ≤ width s.size; have := s.nw; omega
  hnn s := by change _ ≤ width s.size; have := s.area; omega
  cm := dataCode.snd.snd.snd.fst
  cn := dataCode.fst
def bCode : C env (fun s => D.n s.b) := dataCode.snd.fst
def rCode : C env (fun s => D.n s.r) := dataCode.snd.snd.fst
def qCode : C env (fun s => encQ s.q) := dataCode.snd.snd.snd.snd.fst
def tCode : C env (fun s => encV s.t) := dataCode.snd.snd.snd.snd.snd

def solve1 : C env (fun s => encL encV s.fstK) := by
  let c := Matrix.costMatrix1 par Game.q Game.qFit qCode
  have hl (s : Game) : (matrix1 s.m s.q).length+s.n ≤ env.w s := by
    rw [Matrix.length_matrix1]
    change _ ≤ width s.size; have := s.nw; omega
  exact (solveDense Game.m Game.n Game.b par.hm par.hmb par.hb par.cm par.cn bCode
    (fun s => matrix1 s.m s.q) hl c).congr fun s => by rw [Matrix.matrix1_eq]; rfl

def buildStep {κ : Type} {h : Env κ} (e : κ → Game) (sh : Shift env h e)
    (cx : C h (fun i => encL encV (e i).fstK)) :
    C h (fun i => encL encCol (e i).cs) := by
  have hw (i : κ) : (e i).fstK.length ≤ h.w i := by
    rw [Game.fLen,← sh.eq]
    change _ ≤ width (e i).size; have := (e i).nw; omega
  exact Matrix.costCols (d := fun i => (e i).d) (r := fun i => (e i).r) (par.wk sh) (fun i => (e i).q) (fun i j a => by rw [← sh.eq]; exact (e i).qFit j a) (qCode.wk sh)
    (fun i => (e i).t) (fun i => (e i).tFit) (tCode.wk sh) (fun i => (e i).fstK) hw cx
 
def build : C env (fun s => encL encCol s.cs) := C.share solve1 buildStep

def second {ι : Type} {g : Env ι} (s : ι → Game) (sh : Shift env g s)
    (cc : C g (fun i => encL encCol (s i).cs)) : C g (fun i => bit (s i).answer) := by
  let p := par.wk sh
  let L i := (s i).cs
  have hs (i : ι) : (L i).length + 4*((s i).n*(s i).n) ≤ g.w i := by
    rw [← sh.eq]
    unfold L
    rw [Game.cLen]
    change _ ≤ width (s i).size; have := (s i).area; omega
  have hl (i : ι) : (L i).length ≤ g.w i := by have := hs i; omega
  let cl : C g (fun i => D.n (L i).length) :=
    ⟨.len cc.code,fun i => by
      rw [P.run,cc.spec]; simp [encL,D.arr,min_eq_left (hl i),L]⟩
  let A := Matrix.costMatrix2 p L hl cc
  let v := Matrix.costPhase L hl cc
  have hL (i : ι) : (matrix2 (L i)).length + (L i).length ≤ g.w i := by
    rw [Matrix.length_matrix2,add_comm]; exact hs i
  let m i := (s i).m
  let b i := (s i).b
  letI : ∀ i, NeZero (m i) := fun i => Game.instM _
  let M := solveDense m (fun i => (L i).length) b p.hm p.hmb p.hb
    p.cm cl (bCode.wk sh) (fun i => matrix2 (L i)) hL A
  let R i := secondKernel (solver (m i) (b i)) (L i)
  let cR : C g (fun i => encL encV (R i)) :=
    M.congr fun i => by rw [Matrix.matrix2_eq]; rfl
  have hR (i : ι) : (R i).length ≤ g.w i := by
    unfold R; rw [second_size]; exact hs i
  exact test m (fun i => (L i).length) b (fun i => (s i).r) p.hmb p.hb hl
    (fun i => by rw [← sh.eq]; exact (s i).rwid) p.cm cl (rCode.wk sh) R hR
    (fun i => phase (L i)) cR v

def core : C env (fun s => bit s.answer) := C.share build second
end Impl

def program : P := .choose CheckInput.program .zero (.comp Setup.setup.code Impl.core.code)
def run (l : List Bool) := program.run (width l.length) (input l)
theorem run_on_wire (s : Game) : run s.wire = bit s.answer := by
  rw [run,program,P.run,CheckInput.program_on_wire]
  change P.run (width s.size) (.comp Setup.setup.code Impl.core.code) (input s.wire) = _
  rw [P.run,show P.run (width s.size) Setup.setup.code (input s.wire) = Setup.encoded s from Setup.setup.spec s]
  exact Impl.core.spec s

theorem run_invalid (l : List Bool) (h : ¬ ∃ s : Game, s.wire = l) : run l = D.n 0 := by
  rw [run,program,P.run,CheckInput.program_invalid l h]; rfl

theorem accepts (s : Game) : run s.wire = D.n 1 ↔ s.answer = true := by
  rw [run_on_wire]; cases s.answer <;> simp [bit]

end Bits.Wire
