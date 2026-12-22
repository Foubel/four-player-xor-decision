import Bits.Setup
import Bits.KernelCost

namespace Bits.Wire
open Reduction (Vec Col row units unit firstRows firstKernel secondRows secondKernel columns phaseRow)

def solver (m b : ℕ) : Reduction.Solver m :=
  fun {_} R L => Kernel.rows b R L

theorem solver_correct {m b : ℕ} [NeZero m] (h : m < 2 ^ b) :
    Reduction.Correct (solver m b) :=
  fun {_} R L x => Kernel.rows_spec h R L x

theorem first_size {n : ℕ} {d : Fin 4 → ℕ} (m b : ℕ) (q : Reduction.Table d n) :
    (firstKernel (solver m b) q).length = 5*n := by
  unfold firstKernel solver
  rw [Kernel.length_rows, Reduction.length_units, Reduction.length_firstRows]; omega
theorem second_size {n m : ℕ} (b : ℕ) (L : List (Col m n)) :
    (secondKernel (solver m b) L).length = L.length + 4*(n*n) := by
  unfold secondKernel solver
  rw [Kernel.length_rows, Reduction.length_units, Reduction.length_secondRows]

section
variable {ι : Type} {g : Env ι} {m n b r : ι → ℕ}

def makeUnits (m n : ι → ℕ) (hm : ∀ i, 1 < m i)
    (hn : ∀ i, n i ≤ g.w i) (cn : C g (fun i => D.n (n i))) :
    C g (fun i => encL encV (units (m i) (n i))) := by
  suffices c : C g (fun i => D.a (List.ofFn fun a : Fin (n i) => encV (unit (m i) a))) by
    exact c.congr fun i => by rw [units,encL,List.map_map,List.ofFn_eq_map]; rfl
  refine C.tab n (fun i a => encV (unit (m i) a)) hn cn ?_
  intro κ h p sp x cx
  have hn' (i : κ) := (hn (p i)).trans_eq (sp.eq i)
  refine C.tab (fun i => n (p i)) (fun i a => D.n (unit (m (p i)) (x i) a).val)
    hn' (cn.wk sp) ?_
  intro τ h' q sq y cy
  have hw (i : τ) := (hn' (q i)).trans_eq (sq.eq i)
  let c := C.bin .eq cy (cx.wk sq) (fun i => small ((y i).isLt.le.trans (hw i)))
    (fun i => small ((x (q i)).isLt.le.trans (hw i))) (fun i => by
      have := h'.ok i; simp only [Op.eval]; split <;> exact small (by omega))
  exact c.congr fun i => by
    by_cases h : y i = x (q i)
    · simp [Op.eval,unit,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (hm _)]
    · have h' : (y i).val ≠ (x (q i)).val := fun e => h (Fin.ext e)
      simp [Op.eval,unit,h,h']

def solveDense (m n b : ι → ℕ) [∀ i, NeZero (m i)]
    (hm : ∀ i, 1 < m i) (hmb : ∀ i, m i < 2 ^ b i)
    (hb : ∀ i, 2 * b i + 2 ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cn : C g (fun i => D.n (n i)))
    (cb : C g (fun i => D.n (b i)))
    (R : ∀ i, List (Vec (m i) (n i))) (hlen : ∀ i, (R i).length + n i ≤ g.w i)
    (cr : C g (fun i => encL encV (R i))) :
    C g (fun i => encL encV (solver (m i) (b i) ((R i).map row) (units (m i) (n i)))) := by
  have hn (i : ι) := (Nat.le_add_left _ _).trans (hlen i)
  exact costRows hm hmb hb hn cm cn cb R (fun i => units (m i) (n i))
    (fun i => by rw [Reduction.length_units]; exact hlen i) cr (makeUnits m n hm hn cn)

theorem foldAll {A : Type} (f : A → Bool) (L : List A) (z : Bool) :
    L.foldl (fun b x => b && f x) z = (z && L.all f) := by
  induction L generalizing z with
  | nil => simp
  | cons a l ih => simp [ih,Bool.and_assoc]

def test (m n b r : ι → ℕ) [∀ i, NeZero (m i)]
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2 * b i + 2 ≤ g.w i) (hn : ∀ i, n i ≤ g.w i)
    (hr : ∀ i, r i < 2 ^ g.w i)
    (cm : C g (fun i => D.n (m i))) (cn : C g (fun i => D.n (n i)))
    (cr : C g (fun i => D.n (r i)))
    (L : ∀ i, List (Vec (m i) (n i))) (hl : ∀ i, (L i).length ≤ g.w i)
    (u : ∀ i, Vec (m i) (n i))
    (cl : C g (fun i => encL encV (L i))) (cu : C g (fun i => encV (u i))) :
    C g (fun i => bit ((L i).all fun x => decide ((row (u i) x).val % r i = 0))) := by
  let f (i : ι) (x : Vec (m i) (n i)) := decide ((row (u i) x).val % r i = 0)
  let c := C.foldL (fun _ => encV) (fun _ => bit) L (fun _ => true)
    (fun i b x => b && f i x) hl cl (C.one g) (by
      intro κ h e sh prefixList x _ acc cx
      letI : ∀ j, NeZero (m (e j)) := fun j => inferInstanceAs (NeZero (m (e j)))
      let v := C.dot (fun j => m (e j)) (fun j => n (e j)) (fun j => b (e j))
        x (fun j => u (e j)) (fun j => hmb (e j))
        (fun j => (hb _).trans_eq (sh.eq j)) (fun j => (hn _).trans_eq (sh.eq j))
        (cm.wk sh) (cn.wk sh) cx (cu.wk sh)
      let t := C.nmod v (cr.wk sh) (fun j => powBound (hmb (e j))
        ((hb _).trans_eq (sh.eq j)) (ZMod.val_lt _).le) (fun j => by rw [← sh.eq]; exact hr _)
      let ok := C.sel t (C.one h) (C.zero h)
      let z j := (prefixList j).foldl (fun b x => b && f (e j) x) true
      exact (C.sel (x := fun j => (z j).toNat) acc (C.zero h) ok).congr (by
        intro j
        change (if (z j).toNat = 0 then D.n 0 else
          if (row (u (e j)) (x j)).val % r (e j) = 0 then D.n 1 else D.n 0) =
          bit (z j && f (e j) (x j))
        cases z j <;> by_cases ht : (row (u (e j)) (x j)).val % r (e j) = 0 <;>
          simp [bit, f, ht]))
  exact c.congr (by intro i; rw [foldAll, Bool.true_and])
end
end Bits.Wire
