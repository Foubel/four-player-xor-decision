import Bits.Comb
namespace Bits
variable {ι : Type} {g : Env ι} {x y m n b : ι → ℕ}
def C.bin (op : Op) (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i < 2 ^ g.w i) (hy : ∀ i, y i < 2 ^ g.w i)
    (hz : ∀ i, op.eval (x i) (y i) 0 < 2 ^ g.w i) :
    C g (fun i => D.n (op.eval (x i) (y i) 0)) :=
  ⟨.calc op cx.code cy.code .zero, fun i => by
     rw [P.run,cx.spec,cy.spec,P.run]
     simp only [machine,digit,D.num,Nat.zero_mod,Nat.mod_eq_of_lt (hx i),
       Nat.mod_eq_of_lt (hy i),Nat.mod_eq_of_lt (hz i)]⟩
def C.ndiv (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i < 2 ^ g.w i) (hy : ∀ i, y i < 2 ^ g.w i) :
    C g (fun i => D.n (x i / y i)) :=
  C.bin .div cx cy hx hy (fun i => (Nat.div_le_self _ _).trans_lt (hx i))
def C.nmod (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, x i < 2 ^ g.w i) (hy : ∀ i, y i < 2 ^ g.w i) :
    C g (fun i => D.n (x i % y i)) :=
  C.bin .mod cx cy hx hy (fun i => (Nat.mod_le _ _).trans_lt (hx i))
theorem small {x w : ℕ} (h : x ≤ w) : x < 2^w := h.trans_lt (Nat.lt_two_pow_self)
def C.nadd (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hz : ∀ i, x i+y i ≤ g.w i) : C g (fun i => D.n (x i+y i)) :=
  C.bin .add cx cy (fun i => small (by have := hz i; omega))
    (fun i => small (by have := hz i; omega)) (fun i => small (hz i))


theorem powBound {x m b w : ℕ} (hm : m < 2^b) (h : 2*b+2 ≤ w) (hx : x ≤ m) :
    x < 2^w := (hx.trans_lt hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
theorem addBound {x y m b w : ℕ} (hm : m < 2^b) (h : 2*b+2 ≤ w) (hx : x ≤ m) (hy : y ≤ m) :
    x+y < 2^w := by
  refine lt_of_lt_of_le (b := 2^(b+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega
theorem mulBound {x y m b w : ℕ} (hm : m < 2^b) (h : 2*b+2 ≤ w) (hx : x ≤ m) (hy : y ≤ m) :
    x*y < 2^w := by
  refine lt_of_lt_of_le (b := 2^(b+b)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (hx.trans_lt hm) (hy.trans_lt hm)

theorem sub_val (m : ℕ) [NeZero m] (u v : ZMod m) :
    (u.val + m - v.val) % m = (u-v).val := by
  have h : v.val ≤ u.val + m := by have := ZMod.val_lt v; omega
  rw [← ZMod.val_natCast,Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_zero]

theorem scale_val (m : ℕ) [NeZero m] (x : ℕ) (u : ZMod m) :
    (x*u.val) % m = (x • u).val := by
  rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]

theorem fold_add {U : Type} [AddCommMonoid U] (l : List U) (x : U) :
    l.foldl (· + ·) x = x + l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih => simp [ih,add_assoc]

def C.zscale (m b : ι → ℕ) [∀ i, NeZero (m i)] (x : ι → ℕ) (u : (i : ι) → ZMod (m i))
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2*b i+2 ≤ g.w i)
    (hx : ∀ i, x i ≤ m i) (cm : C g (fun i => D.n (m i)))
    (cx : C g (fun i => D.n (x i))) (cu : C g (fun i => D.n (u i).val)) :
    C g (fun i => D.n (x i • u i).val) := by
  have H := fun i => powBound (hmb i) (hb i) (hx i)
  have V := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (u i)).le
  have M := fun i => powBound (hmb i) (hb i) le_rfl
  have T := fun i => mulBound (hmb i) (hb i) (hx i) (ZMod.val_lt (u i)).le
  let c : C g (fun i => D.n (x i * (u i).val)) := C.bin .mul cx cu H V T
  exact (C.nmod c cm T M).congr fun i => congrArg D.n (scale_val (m i) _ _)
def C.zsub (m b : ι → ℕ) [∀ i, NeZero (m i)] (u v : (i : ι) → ZMod (m i))
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2*b i+2 ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cu : C g (fun i => D.n (u i).val))
    (cv : C g (fun i => D.n (v i).val)) : C g (fun i => D.n (u i - v i).val) := by
  have H := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (u i)).le
  have V := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (v i)).le
  have M := fun i => powBound (hmb i) (hb i) le_rfl
  have T := fun i => addBound (hmb i) (hb i) (ZMod.val_lt (u i)).le le_rfl
  let x : C g (fun i => D.n ((u i).val + m i)) := C.bin .add cu cm H M T
  have z : ∀ i, (u i).val + m i - (v i).val < 2 ^ g.w i :=
    fun i => (Nat.sub_le _ _).trans_lt (T i)
  let c : C g (fun i => D.n ((u i).val + m i - (v i).val)) := C.bin .sub x cv T V z
  exact (C.nmod c cm z M).congr fun i => congrArg D.n (sub_val (m i) _ _)
def C.zmul (m b : ι → ℕ) [∀ i, NeZero (m i)] (u v : (i : ι) → ZMod (m i))
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2*b i+2 ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cu : C g (fun i => D.n (u i).val))
    (cv : C g (fun i => D.n (v i).val)) : C g (fun i => D.n (u i * v i).val) := by
  have H := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (u i)).le
  have V := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (v i)).le
  have M := fun i => powBound (hmb i) (hb i) le_rfl
  have T := fun i => mulBound (hmb i) (hb i) (ZMod.val_lt (u i)).le (ZMod.val_lt (v i)).le
  let c : C g (fun i => D.n ((u i).val * (v i).val)) := C.bin .mul cu cv H V T
  exact (C.nmod c cm T M).congr fun i => congrArg D.n (ZMod.val_mul _ _).symm
def C.zadd (m b : ι → ℕ) [∀ i, NeZero (m i)] (u v : (i : ι) → ZMod (m i))
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2*b i+2 ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cu : C g (fun i => D.n (u i).val))
    (cv : C g (fun i => D.n (v i).val)) : C g (fun i => D.n (u i + v i).val) := by
  have H := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (u i)).le
  have V := fun i => powBound (hmb i) (hb i) (ZMod.val_lt (v i)).le
  have M := fun i => powBound (hmb i) (hb i) le_rfl
  have T := fun i => addBound (hmb i) (hb i) (ZMod.val_lt (u i)).le (ZMod.val_lt (v i)).le
  let c : C g (fun i => D.n ((u i).val + (v i).val)) := C.bin .add cu cv H V T
  exact (C.nmod c cm T M).congr fun i => congrArg D.n (ZMod.val_add _ _).symm

def C.sumZ (m n b : ι → ℕ) [∀ i, NeZero (m i)]
    (u : (i : ι) → Fin (n i) → ZMod (m i))
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2*b i+2 ≤ g.w i) (hn : ∀ i,n i ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cn : C g (fun i => D.n (n i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : (j : κ) → Fin (n (e j))), C h (fun j => D.n (x j).val) →
      C h (fun j => D.n (u (e j) (x j)).val)) :
    C g (fun i => D.n (∑ e, u i e).val) := by
  let f : (i : ι) → ZMod (m i) → D := fun _ x => D.n x.val
  let L := fun i => List.ofFn (u i)
  let c : C g (fun i => encL (f i) (L i)) :=
    (C.tab n (fun i j => f i (u i j)) hn cn step).congr (by
      intro i
      simp only [encL,L,List.map_ofFn]
      rfl)
  let z : C g (fun i => f i 0) := (C.zero g).congr (by simp [f])
  let h : C g (fun i => f i ((L i).foldl (· + ·) 0)) := C.foldL f f L
      (fun _ => 0) (fun _ x y => x+y) (by intro i; simpa [L] using hn i) c z
      (fun {κ} {h} e s p x _ ca cx => C.zadd (fun j => m (e j)) (fun j => b (e j))
        (fun j => (p j).foldl (· + ·) 0) x (fun j => hmb (e j))
        (fun j => by rw [← s.eq]; exact hb _) (cm.wk s) ca cx)
  exact h.congr (by intro i; simp [f,fold_add,L,List.sum_ofFn])

def C.dot (m n b : ι → ℕ) [∀ i, NeZero (m i)]
    (u v : (i : ι) → Fin (n i) → ZMod (m i))
    (hmb : ∀ i, m i < 2 ^ b i) (hb : ∀ i, 2*b i+2 ≤ g.w i) (hn : ∀ i,n i ≤ g.w i)
    (cm : C g (fun i => D.n (m i))) (cn : C g (fun i => D.n (n i)))
    (cu : C g (fun i => encV (u i))) (cv : C g (fun i => encV (v i))) :
    C g (fun i => D.n (∑ e, u i e * v i e).val) := by
  apply C.sumZ m n b (fun i e => u i e * v i e) hmb hb hn cm cn
  intro κ h e s j cj
  have hn' : ∀ i, n (e i) ≤ h.w i := by intro i; rw [← s.eq]; exact hn _
  exact C.zmul (fun i => m (e i)) (fun i => b (e i))
    (fun i => u (e i) (j i)) (fun i => v (e i) (j i))
    (fun i => hmb (e i)) (by intro i;rw [← s.eq];exact hb _) (cm.wk s)
    (C.getV (fun i => u (e i)) j hn' (cu.wk s) cj)
    (C.getV (fun i => v (e i)) j hn' (cv.wk s) cj)
end Bits
