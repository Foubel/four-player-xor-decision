import Bits.Residue
import Bits.Reduction

/-!
Dense coefficient matrices for the two modular systems and their programs
in the bounded word model. Only the labels that occur in the input are read.
-/

namespace Bits.Matrix
open Reduction (Vec Col row indicator liftCol commCol)
variable {m n r : ℕ} {d : Fin 4 → ℕ}

def encQ (q : Reduction.Table d n) : D :=
  D.a (List.ofFn fun i : Fin 4 => D.a (List.ofFn fun e : Fin n => D.n (q i e).val))

def encCol (v : Col m n) : D :=
  D.p (D.a (List.ofFn fun i : Fin 4 =>
    D.a (List.ofFn fun a : Fin n => encV (v.1 i a)))) (D.n v.2.val)

def matrix1 (m : ℕ) (q : Reduction.Table d n) : List (Vec m n) :=
  (List.finRange 4).flatMap fun i => (List.finRange n).map (indicator m q i)

def cols (q : Reduction.Table d n) (t : Fin n → ZMod r) (L : List (Vec m n)) :
    List (Col m n) :=
  L.map (liftCol q t) ++
  (List.finRange n).flatMap fun e => (List.finRange n).map (commCol m q e)

def matrix2 (L : List (Col m n)) : List (Vec m L.length) :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange n).flatMap fun a =>
      (List.finRange n).map fun b j => (L.get j).1 i a b

def phase (L : List (Col m n)) : Vec m L.length := fun j => (L.get j).2

theorem matrix1_eq (m : ℕ) (q : Reduction.Table d n) :
    (matrix1 m q).map row = Reduction.firstRows m q := by
  simp only [matrix1, List.map_flatMap, List.map_map, Function.comp_def, Reduction.firstRows]

theorem cols_eq (K : Reduction.Solver m) (q : Reduction.Table d n) (t : Fin n → ZMod r) :
    cols q t (Reduction.firstKernel K q) = Reduction.columns K q t := rfl

theorem matrix2_eq (L : List (Col m n)) :
    (matrix2 L).map row = Reduction.secondRows L := by
  simp only [matrix2, List.map_flatMap, List.map_map, Function.comp_def, Reduction.secondRows]

theorem phase_eq (L : List (Col m n)) : row (phase L) = Reduction.phaseRow L := rfl

theorem length_matrix1 (m : ℕ) (q : Reduction.Table d n) :
    (matrix1 m q).length = 4 * n := by
  rw [← List.length_map (f := row), matrix1_eq, Reduction.length_firstRows]

theorem length_matrix2 (L : List (Col m n)) :
    (matrix2 L).length = 4 * (n * n) := by
  rw [← List.length_map (f := row), matrix2_eq, Reduction.length_secondRows]

private theorem length_flatFin {α : Type} (f : Fin n → Fin n → α) :
    ((List.finRange n).flatMap fun e => (List.finRange n).map (f e)).length = n * n := by
  rw [List.length_flatMap]
  simp [List.map_const']

theorem length_cols (q : Reduction.Table d n) (t : Fin n → ZMod r) (L : List (Vec m n)) :
    (cols q t L).length = L.length + n * n := by
  rw [cols, List.length_append, List.length_map, length_flatFin]

section Programs

variable {ι κ : Type} {g : Env ι} {h : Env κ} {m n r b : ι → ℕ} {d : ι → Fin 4 → ℕ}

structure Params (g : Env ι) (m n b : ι → ℕ) where
  hm : ∀ i, 1 < m i
  hmb : ∀ i, m i < 2 ^ b i
  hb : ∀ i, 2 * b i + 2 ≤ g.w i
  hn : ∀ i, n i ≤ g.w i
  hnn : ∀ i, n i * n i ≤ g.w i
  cm : C g (fun i => D.n (m i))
  cn : C g (fun i => D.n (n i))

def Params.wk (p : Params g m n b) {e : κ → ι} (s : Shift g h e) :
    Params h (fun j => m (e j)) (fun j => n (e j)) (fun j => b (e j)) where
  hm j := p.hm (e j)
  hmb j := p.hmb (e j)
  hb j := (p.hb (e j)).trans_eq (s.eq j)
  hn j := (p.hn (e j)).trans_eq (s.eq j)
  hnn j := (p.hnn (e j)).trans_eq (s.eq j)
  cm := p.cm.wk s
  cn := p.cn.wk s


private def tabL {A : ι → Type} (k : ι → ℕ) (a : (i : ι) → A i → D)
    (f : (i : ι) → Fin (k i) → A i)
    (hk : ∀ i, k i ≤ g.w i) (ck : C g (fun i => D.n (k i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : (j : κ) → Fin (k (e j))), C h (fun j => D.n (x j).val) →
      C h (fun j => a (e j) (f (e j) (x j)))) :
    C g (fun i => encL (a i) ((List.finRange (k i)).map (f i))) :=
  (C.tab k (fun i x => a i (f i x)) hk ck step).congr fun i => by
    rw [encL, List.map_map, List.ofFn_eq_map]
    rfl

private def flatTab {A : ι → Type} (k : ι → ℕ) (a : (i : ι) → A i → D)
    (f : (i : ι) → Fin (k i) → List (A i))
    (hk : ∀ i, k i ≤ g.w i) (hf : ∀ i x, (f i x).length ≤ g.w i)
    (ck : C g (fun i => D.n (k i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : (j : κ) → Fin (k (e j))), C h (fun j => D.n (x j).val) →
      C h (fun j => encL (a (e j)) (f (e j) (x j)))) :
    C g (fun i => encL (a i) ((List.finRange (k i)).flatMap (f i))) := by
  let L i := (List.finRange (k i)).map (f i)
  have ho : ∀ i, (L i).length ≤ g.w i := by intro i; simpa [L] using hk i
  have hi : ∀ i, ∀ x ∈ L i, x.length ≤ g.w i := by
    intro i
    exact List.forall_mem_map.mpr fun x _ => hf i x
  exact (C.flatL a L ho hi (tabL k (fun i => encL (a i)) f hk ck step)).congr fun i => by
    simp [L, List.flatMap_def]

private def projectV {A : ι → Type} (a : (i : ι) → A i → D) (L : ∀ i, List (A i))
    (f : (i : ι) → A i → ZMod (m i)) (hl : ∀ i, (L i).length ≤ g.w i)
    (cl : C g (fun i => encL (a i) (L i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : (j : κ) → A (e j)), (∀ j, x j ∈ L (e j)) →
      C h (fun j => a (e j) (x j)) → C h (fun j => D.n (f (e j) (x j)).val)) :
    C g (fun i => encV (fun j => f i ((L i).get j))) :=
  (C.mapL a (fun _ z => D.n z.val) L f hl cl step).congr fun i => by
    rw [encL, encV, List.map_map]
    exact congrArg D.a (by
      conv => lhs; arg 2; rw [← List.ofFn_get (L i)]
      rw [List.map_ofFn]
      rfl)


private theorem four_le (g : Env ι) (i : ι) : 4 ≤ g.w i :=
  le_trans (by decide : 4 ≤ 8) (g.ok i)

private def four (g : Env ι) : C g (fun _ => D.n 4) :=
  let two := C.nadd (C.one g) (C.one g) (fun i => le_trans (by decide : 1 + 1 ≤ 8) (g.ok i))
  C.nadd two two (four_le g)

private def getCol (p : Params g m n b) (v : ∀ i, Col (m i) (n i))
    (cv : C g (fun i => encCol (v i)))
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val)) :
    C g (fun i => D.n ((v i).1 (j i) (x i) (y i)).val) :=
  let c₁ := C.getFn (fun _ => 4)
      (fun i k => D.a (List.ofFn fun a => encV ((v i).1 k a))) j (four_le g) (C.fst cv) cj
  let c₂ := C.getFn n (fun i a => encV ((v i).1 (j i) a)) x p.hn c₁ cx
  C.getV (fun i => (v i).1 (j i) (x i)) y p.hn c₂ cy

private def costRow2 (p : Params g m n b) (L : ∀ i, List (Col (m i) (n i)))
    (hL : ∀ i, (L i).length ≤ g.w i) (cL : C g (fun i => encL encCol (L i)))
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val)) :
    C g (fun i => encV (fun a => ((L i).get a).1 (j i) (x i) (y i))) :=
  projectV (fun _ => encCol) L (fun i v => v.1 (j i) (x i) (y i)) hL cL
    (fun e s v _ cv => getCol (p.wk s) v cv (j ∘ e) (cj.wk s)
      (fun a => x (e a)) (cx.wk s) (fun a => y (e a)) (cy.wk s))

def costMatrix2 (p : Params g m n b) (L : ∀ i, List (Col (m i) (n i)))
    (hL : ∀ i, (L i).length ≤ g.w i) (cL : C g (fun i => encL encCol (L i))) :
    C g (fun i => encL encV (matrix2 (L i))) := by
  refine flatTab (fun _ => 4) (fun _ => encV)
    (fun i j => (List.finRange (n i)).flatMap fun x =>
      (List.finRange (n i)).map fun y a => ((L i).get a).1 j x y)
    (four_le g) (fun i j => by rw [length_flatFin]; exact p.hnn i) (four g) ?_
  intro κ h e s j cj
  let p₁ := p.wk s
  refine flatTab (fun a => n (e a)) (fun _ => encV)
    (fun a x => (List.finRange (n (e a))).map fun y l =>
      ((L (e a)).get l).1 (j a) x y)
    p₁.hn (fun a x => by simpa using p₁.hn a) p₁.cn ?_
  intro σ H u v x cx
  let p₂ := p₁.wk v
  refine tabL (fun a => n (e (u a))) (fun _ => encV)
    (fun a y l => ((L (e (u a))).get l).1 (j (u a)) (x a) y)
    p₂.hn p₂.cn ?_
  intro τ G w z y cy
  exact costRow2 (p₂.wk z) (fun a => L (e (u (w a))))
    (fun a => (hL _).trans_eq ((s.eq _).trans ((v.eq _).trans (z.eq a))))
    (((cL.wk s).wk v).wk z) (fun a => j (u (w a))) ((cj.wk v).wk z)
    (fun a => x (w a)) (cx.wk z) y cy

def costPhase (L : ∀ i, List (Col (m i) (n i)))
    (hL : ∀ i, (L i).length ≤ g.w i) (cL : C g (fun i => encL encCol (L i))) :
    C g (fun i => encV (phase (L i))) :=
  projectV (fun _ => encCol) L (fun _ v => v.2) hL cL (fun _ _ _ _ cv => C.snd cv)


private def gateEq {k : ι → ℕ} (x y : ∀ i, Fin (k i))
    (hx : ∀ i, (x i).val < 2 ^ g.w i) (hy : ∀ i, (y i).val < 2 ^ g.w i)
    (cx : C g (fun i => D.n (x i).val)) (cy : C g (fun i => D.n (y i).val))
    (u : ∀ i, ZMod (m i)) (cu : C g (fun i => D.n (u i).val)) :
    C g (fun i => D.n (if x i = y i then u i else 0).val) := by
  let z := C.bin .eq cx cy hx hy (fun i => by
    have := g.ok i
    simp only [Op.eval]
    split <;> exact small (by omega))
  refine (C.sel z (C.zero g) cu).congr ?_
  intro i
  by_cases he : x i = y i <;> simp [Op.eval, Fin.val_inj, he]

private def gateLt {k : ι → ℕ} (x y : ∀ i, Fin (k i))
    (hx : ∀ i, (x i).val < 2 ^ g.w i) (hy : ∀ i, (y i).val < 2 ^ g.w i)
    (cx : C g (fun i => D.n (x i).val)) (cy : C g (fun i => D.n (y i).val))
    (u : ∀ i, ZMod (m i)) (cu : C g (fun i => D.n (u i).val)) :
    C g (fun i => D.n (if x i < y i then u i else 0).val) := by
  let z := C.bin .lt cx cy hx hy (fun i => by
    have := g.ok i
    simp only [Op.eval]
    split <;> exact small (by omega))
  refine (C.sel z (C.zero g) cu).congr ?_
  intro i
  by_cases he : (x i).val < (y i).val <;> simp [Op.eval, Fin.lt_def, he]

private structure Input (g : Env ι) (m n b : ι → ℕ) (d : ι → Fin 4 → ℕ) where
  p : Params g m n b
  q : ∀ i, Reduction.Table (d i) (n i)
  hq : ∀ i j e, (q i j e).val < 2 ^ g.w i
  cq : C g (fun i => encQ (q i))

private def Input.wk (a : Input g m n b d) {e : κ → ι} (s : Shift g h e) :
    Input h (fun j => m (e j)) (fun j => n (e j)) (fun j => b (e j)) (fun j => d (e j)) where
  p := a.p.wk s
  q j := a.q (e j)
  hq j i x := by rw [← s.eq]; exact a.hq _ i x
  cq := a.cq.wk s

private def Input.getQ (a : Input g m n b d)
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val)) :
    C g (fun i => D.n (a.q i (j i) (x i)).val) :=
  let c₁ := C.getFn (fun _ => 4)
    (fun i k => D.a (List.ofFn fun e => D.n (a.q i k e).val)) j (four_le g) a.cq cj
  C.getFn n (fun i e => D.n (a.q i (j i) e).val) x a.p.hn c₁ cx

private def Input.eqQ (a : Input g m n b d)
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val))
    (u : ∀ i, ZMod (m i)) (cu : C g (fun i => D.n (u i).val)) :
    C g (fun i => D.n (if a.q i (j i) (x i) = a.q i (j i) (y i) then u i else 0).val) :=
  gateEq (fun i => a.q i (j i) (x i)) (fun i => a.q i (j i) (y i))
    (fun i => a.hq i _ _) (fun i => a.hq i _ _)
    (a.getQ j cj x cx) (a.getQ j cj y cy) u cu

private def Input.ltQ (a : Input g m n b d)
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val))
    (u : ∀ i, ZMod (m i)) (cu : C g (fun i => D.n (u i).val)) :
    C g (fun i => D.n (if a.q i (j i) (x i) < a.q i (j i) (y i) then u i else 0).val) :=
  gateLt (fun i => a.q i (j i) (x i)) (fun i => a.q i (j i) (y i))
    (fun i => a.hq i _ _) (fun i => a.hq i _ _)
    (a.getQ j cj x cx) (a.getQ j cj y cy) u cu

private def Input.ind (a : Input g m n b d)
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val)) :
    C g (fun i => D.n (indicator (m i) (a.q i) (j i) (x i) (y i)).val) :=
  a.eqQ j cj y cy x cx (fun _ => 1) ((C.one g).congr fun i => by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (a.p.hm i)])

def costMatrix1 (p : Params g m n b) (q : ∀ i, Reduction.Table (d i) (n i))
    (hq : ∀ i j e, (q i j e).val < 2 ^ g.w i) (cq : C g (fun i => encQ (q i))) :
    C g (fun i => encL encV (matrix1 (m i) (q i))) := by
  let a : Input g m n b d := ⟨p, q, hq, cq⟩
  refine flatTab (fun _ => 4) (fun _ => encV)
    (fun i j => (List.finRange (n i)).map (indicator (m i) (q i) j))
    (four_le g) (fun i _ => by simpa using p.hn i) (four g) ?_
  intro κ h e s j cj
  let a₁ := a.wk s
  refine tabL (fun i => n (e i)) (fun _ => encV)
    (fun i => indicator (m (e i)) (q (e i)) (j i)) a₁.p.hn a₁.p.cn ?_
  intro σ H u v x cx
  let a₂ := a₁.wk v
  refine C.tab (fun i => n (e (u i)))
    (fun i y => D.n (indicator (m (e (u i))) (q (e (u i))) (j (u i)) (x i) y).val)
    a₂.p.hn a₂.p.cn ?_
  intro τ G w z y cy
  exact (a₂.wk z).ind (fun i => j (u (w i))) ((cj.wk v).wk z)
    (fun i => x (w i)) (cx.wk z) y cy


/-! Each intermediate column is materialized by three nested tabulations
and one additional scalar for the phase. -/

private def shifts {σ : Type} {H : Env σ} {e : κ → ι} {u : σ → κ}
    (s : Shift g h e) (v : Shift h H u) : Shift g H (fun a => e (u a)) where
  eq a := (s.eq _).trans (v.eq a)
  src := s.src.wk v

private def buildCol (p : Params g m n b) (v : ∀ i, Col (m i) (n i))
    (cp : C g (fun i => D.n (v i).2.val))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (j : κ → Fin 4), C h (fun i => D.n (j i).val) →
      ∀ (x : ∀ i, Fin (n (e i))), C h (fun i => D.n (x i).val) →
      ∀ (y : ∀ i, Fin (n (e i))), C h (fun i => D.n (y i).val) →
      C h (fun i => D.n ((v (e i)).1 (j i) (x i) (y i)).val)) :
    C g (fun i => encCol (v i)) := by
  refine C.pair ?_ cp
  refine C.tab (fun _ => 4)
    (fun i j => D.a (List.ofFn fun x => encV ((v i).1 j x))) (four_le g) (four g) ?_
  intro κ h e s j cj
  let p₁ := p.wk s
  refine C.tab (fun a => n (e a))
    (fun a x => encV ((v (e a)).1 (j a) x)) p₁.hn p₁.cn ?_
  intro σ H u z x cx
  let p₂ := p₁.wk z
  refine C.tab (fun a => n (e (u a)))
    (fun a y => D.n ((v (e (u a))).1 (j (u a)) (x a) y).val) p₂.hn p₂.cn ?_
  intro τ G w t y cy
  let s₃ := shifts (shifts s z) t
  exact step (fun a => e (u (w a))) s₃ (fun a => j (u (w a)))
    ((cj.wk z).wk t) (fun a => x (w a)) (cx.wk t) y cy

private theorem Params.neZero (p : Params g m n b) (i : ι) : NeZero (m i) :=
  ⟨(lt_trans (by decide : 0 < 1) (p.hm i)).ne'⟩

private def Input.commEntry (a : Input g m n b d)
    (e : ∀ i, Fin (n i)) (ce : C g (fun i => D.n (e i).val))
    (f : ∀ i, Fin (n i)) (cf : C g (fun i => D.n (f i).val))
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val)) :
    C g (fun i => D.n ((commCol (m i) (a.q i) (e i) (f i)).1 (j i) (x i) (y i)).val) := by
  let p := a.p
  letI : ∀ i, NeZero (m i) := p.neZero
  let z₁ i := indicator (m i) (a.q i) (j i) (x i) (e i)
  let z₂ i := indicator (m i) (a.q i) (j i) (y i) (f i)
  let z₃ i := indicator (m i) (a.q i) (j i) (x i) (f i)
  let z₄ i := indicator (m i) (a.q i) (j i) (y i) (e i)
  let c₁ := C.zmul m b z₁ z₂ p.hmb p.hb p.cm (a.ind j cj x cx e ce) (a.ind j cj y cy f cf)
  let c₂ := C.zmul m b z₃ z₄ p.hmb p.hb p.cm (a.ind j cj x cx f cf) (a.ind j cj y cy e ce)
  let c := C.zsub m b (fun i => z₁ i * z₂ i) (fun i => z₃ i * z₄ i) p.hmb p.hb p.cm c₁ c₂
  exact a.ltQ j cj x cx y cy (fun i => z₁ i * z₂ i - z₃ i * z₄ i) c

private def Input.costComm (a : Input g m n b d)
    (e : ∀ i, Fin (n i)) (ce : C g (fun i => D.n (e i).val))
    (f : ∀ i, Fin (n i)) (cf : C g (fun i => D.n (f i).val)) :
    C g (fun i => encCol (commCol (m i) (a.q i) (e i) (f i))) := by
  refine buildCol a.p (fun i => commCol (m i) (a.q i) (e i) (f i))
    ((C.zero g).congr fun i => by simp [commCol]) ?_
  intro κ h u s
  exact (a.wk s).commEntry (fun i => e (u i)) (ce.wk s) (fun i => f (u i)) (cf.wk s)

private def Input.costComms (a : Input g m n b d) :
    C g (fun i => encL encCol ((List.finRange (n i)).flatMap fun e =>
      (List.finRange (n i)).map (commCol (m i) (a.q i) e))) := by
  refine flatTab n (fun _ => encCol)
    (fun i e => (List.finRange (n i)).map (commCol (m i) (a.q i) e)) a.p.hn
    (fun i _ => by simpa using a.p.hn i) a.p.cn ?_
  intro κ h u s e ce
  let a₁ := a.wk s
  refine tabL (fun i => n (u i)) (fun _ => encCol)
    (fun i => commCol (m (u i)) (a.q (u i)) (e i)) a₁.p.hn a₁.p.cn ?_
  intro σ H v t f cf
  exact (a₁.wk t).costComm (fun i => e (v i)) (ce.wk t) f cf


private def pairTerm {m n : ℕ} {d : Fin 4 → ℕ} (q : Reduction.Table d n)
    (u : Vec m n) (j : Fin 4) (x y e f : Fin n) : ZMod m :=
  if e < f ∧ q j e = q j x ∧ q j f = q j y then u e * u f else 0

private def Input.costTerm (a : Input g m n b d)
    (u : ∀ i, Vec (m i) (n i)) (cu : C g (fun i => encV (u i)))
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val))
    (e : ∀ i, Fin (n i)) (ce : C g (fun i => D.n (e i).val))
    (f : ∀ i, Fin (n i)) (cf : C g (fun i => D.n (f i).val)) :
    C g (fun i => D.n (pairTerm (a.q i) (u i) (j i) (x i) (y i) (e i) (f i)).val) := by
  let p := a.p
  letI : ∀ i, NeZero (m i) := p.neZero
  let c := C.zmul m b (fun i => u i (e i)) (fun i => u i (f i)) p.hmb p.hb p.cm
    (C.getV u e p.hn cu ce) (C.getV u f p.hn cu cf)
  let l i := u i (e i) * u i (f i)
  let z i := if a.q i (j i) (f i) = a.q i (j i) (y i) then l i else 0
  let w i := if a.q i (j i) (e i) = a.q i (j i) (x i) then z i else 0
  let cz := a.eqQ j cj f cf y cy l c
  let cw := a.eqQ j cj e ce x cx z cz
  refine (gateLt e f (fun i => small ((e i).isLt.le.trans (p.hn i)))
    (fun i => small ((f i).isLt.le.trans (p.hn i))) ce cf w cw).congr ?_
  intro i
  simp only [pairTerm, w, z, l, ite_and]

private def Input.costQuadratic (a : Input g m n b d)
    (u : ∀ i, Vec (m i) (n i)) (cu : C g (fun i => encV (u i)))
    (j : ι → Fin 4) (cj : C g (fun i => D.n (j i).val))
    (x : ∀ i, Fin (n i)) (cx : C g (fun i => D.n (x i).val))
    (y : ∀ i, Fin (n i)) (cy : C g (fun i => D.n (y i).val)) :
    C g (fun i => D.n (∑ e, ∑ f,
      pairTerm (a.q i) (u i) (j i) (x i) (y i) e f).val) := by
  let p := a.p
  letI : ∀ i, NeZero (m i) := p.neZero
  let z i := pairTerm (a.q i) (u i) (j i) (x i) (y i)
  refine C.sumZ m n b (fun i e => ∑ f, z i e f) p.hmb p.hb p.hn p.cm p.cn ?_
  intro κ h k s e ce
  let a₁ := a.wk s
  let p₁ := a₁.p
  letI : ∀ i, NeZero (m (k i)) := p₁.neZero
  refine C.sumZ (fun i => m (k i)) (fun i => n (k i)) (fun i => b (k i))
    (fun i => z (k i) (e i)) p₁.hmb p₁.hb p₁.hn p₁.cm p₁.cn ?_
  intro σ H l t f cf
  let st := shifts s t
  exact (a.wk st).costTerm (fun i => u (k (l i))) (cu.wk st)
    (fun i => j (k (l i))) (cj.wk st) (fun i => x (k (l i))) (cx.wk st)
    (fun i => y (k (l i))) (cy.wk st) (fun i => e (l i)) (ce.wk t) f cf

private def costTarget (m : ι → ℕ) (t : ∀ i, Fin (n i) → ZMod (r i))
    (ht : ∀ i e, (t i e).val < m i) (ct : C g (fun i => encV (t i))) :
    C g (fun i => encV (fun e => ((t i e).val : ZMod (m i)))) := by
  refine ct.congr ?_
  intro i
  rw [encV, encV]
  congr 2
  funext e
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ht i e)]

private def Input.costLift (a : Input g m n b d)
    (t : ∀ i, Fin (n i) → ZMod (r i))
    (ht : ∀ i e, (t i e).val < m i) (ct : C g (fun i => encV (t i)))
    (u : ∀ i, Vec (m i) (n i)) (cu : C g (fun i => encV (u i))) :
    C g (fun i => encCol (liftCol (a.q i) (t i) (u i))) := by
  let p := a.p
  letI : ∀ i, NeZero (m i) := p.neZero
  let c := C.dot m n b u (fun i e => ((t i e).val : ZMod (m i))) p.hmb p.hb p.hn
    p.cm p.cn cu (costTarget m t ht ct)
  refine buildCol p (fun i => liftCol (a.q i) (t i) (u i)) c ?_
  intro κ h k s j cj x cx y cy
  let a₁ := a.wk s
  exact a₁.ltQ j cj x cx y cy
    (fun i => ∑ e, ∑ f, pairTerm (a.q (k i)) (u (k i)) (j i) (x i) (y i) e f)
    (a₁.costQuadratic (fun i => u (k i)) (cu.wk s) j cj x cx y cy)

def costCols (p : Params g m n b) (q : ∀ i, Reduction.Table (d i) (n i))
    (hq : ∀ i j e, (q i j e).val < 2 ^ g.w i) (cq : C g (fun i => encQ (q i)))
    (t : ∀ i, Fin (n i) → ZMod (r i))
    (ht : ∀ i e, (t i e).val < m i) (ct : C g (fun i => encV (t i)))
    (L : ∀ i, List (Vec (m i) (n i))) (hL : ∀ i, (L i).length ≤ g.w i)
    (cL : C g (fun i => encL encV (L i))) :
    C g (fun i => encL encCol (cols (q i) (t i) (L i))) := by
  let a : Input g m n b d := ⟨p, q, hq, cq⟩
  let f i := liftCol (m := m i) (q i) (t i)
  let v i := (List.finRange (n i)).flatMap fun e =>
    (List.finRange (n i)).map (commCol (m i) (q i) e)
  refine C.catL (fun _ => encCol) (fun i => (L i).map (f i)) v
    (fun i => by simpa using hL i) (fun i => by unfold v; rw [length_flatFin]; exact p.hnn i)
    ?_ a.costComms
  refine C.mapL (fun _ => encV) (fun _ => encCol) L f hL cL ?_
  intro κ h k s u _ cu
  exact (a.wk s).costLift (fun i => t (k i)) (fun i e => ht (k i) e) (ct.wk s) u cu

#print axioms costMatrix1
#print axioms costCols
#print axioms costMatrix2
#print axioms costPhase

end Programs
end Bits.Matrix
