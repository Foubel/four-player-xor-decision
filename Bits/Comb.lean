import Bits.Model
namespace Bits
variable {ι : Type} {g : Env ι}
variable {A B : ι → Type} {a : (i : ι) → A i → D} {b : (i : ι) → B i → D}
variable {L L' : (i : ι) → List (A i)} {k : ι → ℕ}

def C.foldL (a : (i : ι) → A i → D) (b : (i : ι) → B i → D)
    (L : (i : ι) → List (A i)) (z : (i : ι) → B i)
    (f : (i : ι) → B i → A i → B i)
    (hl : ∀ i, (L i).length ≤ g.w i) (cl : C g (fun i => encL (a i) (L i)))
    (cz : C g (fun i => b i (z i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (u : (j : κ) → List (A (e j))) (x : (j : κ) → A (e j)),
      (∀ j, List.IsPrefix (u j ++ [x j]) (L (e j))) →
      C h (fun j => b (e j) ((u j).foldl (f (e j)) (z (e j)))) →
      C h (fun j => a (e j) (x j)) →
      C h (fun j => b (e j) (f (e j) ((u j).foldl (f (e j)) (z (e j))) (x j)))) :
    C g (fun i => b i ((L i).foldl (f i) (z i))) := by
  let J := (i : ι) × {p : List (A i) × A i // List.IsPrefix (p.1 ++ [p.2]) (L i)}
  let e : J → ι := fun j => j.1
  let u : (j : J) → List (A (e j)) := fun j => j.2.val.1
  let x : (j : J) → A (e j) := fun j => j.2.val.2
  let z' := fun j => D.p (b (e j) ((u j).foldl (f (e j)) (z (e j)))) (a (e j) (x j))
  let t := step e (g.shift e z') u x (fun j => j.2.property)
    (C.fst (g.last e z')) (C.snd (g.last e z'))
  refine ⟨.fold cl.code cz.code t.code,fun i => ?_⟩
  rw [P.run,cl.spec,cz.spec]
  change ((L i).map (a i) |>.take (g.w i)).foldl _ _ = _
  rw [List.take_of_length_le (by simpa using hl i)]
  suffices hh : ∀ l : List (A i), List.IsPrefix l (L i) →
      (l.map (a i)).foldl (fun z₁ x₁ => t.code.run (g.w i) (.p (g.mem i) (.p z₁ x₁)))
      (b i (z i)) = b i (l.foldl (f i) (z i)) from hh _ (by simp)
  intro l
  induction l using List.reverseRecOn with
  | nil => intro; rfl
  | append_singleton l y ih =>
    intro h
    rw [List.map_append,List.foldl_append,ih ((List.prefix_append _ _).trans h),List.foldl_append]
    exact t.spec ⟨i,⟨(l,y),h⟩⟩

def C.iter (a : (i : ι) → A i → D) (z : (i : ι) → A i)
    (f : (i : ι) → A i → A i) (hk : ∀ i, k i ≤ g.w i)
    (ck : C g (fun i => D.n (k i))) (cz : C g (fun i => a i (z i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (u : κ → ℕ), (∀ j, u j < k (e j)) →
      C h (fun j => a (e j) ((f (e j))^[u j] (z (e j)))) →
      C h (fun j => a (e j) (f (e j) ((f (e j))^[u j] (z (e j)))))) :
    C g (fun i => a i ((f i)^[k i] (z i))) := by
  let J := (i : ι) × Fin (k i)
  let e : J → ι := fun j => j.1
  let v : J → D := fun j => a j.1 ((f j.1)^[j.2.val] (z j.1))
  let t := step e (g.shift e v) (fun j => j.2.val) (fun j => j.2.isLt) (g.last e v)
  refine ⟨.iter ck.code cz.code t.code, fun i => ?_⟩
  rw [P.run,ck.spec,cz.spec,D.num,min_eq_left (hk i)]
  suffices hh : ∀ l ≤ k i, (fun s => t.code.run (g.w i) (.p (g.mem i) s))^[l] (a i (z i)) =
      a i ((f i)^[l] (z i)) from hh _ le_rfl
  intro l
  induction l with
  | zero => intro; rfl
  | succ l ih =>
    intro h
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    exact t.spec ⟨i,⟨l,h⟩⟩

def C.mapL (a : (i : ι) → A i → D) (b : (i : ι) → B i → D)
    (L : (i : ι) → List (A i)) (f : (i : ι) → A i → B i)
    (hl : ∀ i, (L i).length ≤ g.w i) (cl : C g (fun i => encL (a i) (L i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : (j : κ) → A (e j)), (∀ j, x j ∈ L (e j)) →
      C h (fun j => a (e j) (x j)) →
      C h (fun j => b (e j) (f (e j) (x j)))) :
    C g (fun i => encL (b i) ((L i).map (f i))) := by
  let J := (i : ι) × {x : A i // x ∈ L i}
  let e : J → ι := fun j => j.1
  let v : J → D := fun j => a j.1 j.2.val
  let t := step e (g.shift e v) (fun j => j.2.val) (fun j => j.2.property) (g.last e v)
  refine ⟨.map cl.code t.code, fun i => ?_⟩
  rw [P.run,cl.spec]
  simp only [encL,D.arr,List.take_of_length_le (show ((L i).map (a i)).length ≤ g.w i by simpa using hl i),List.map_map]
  apply congrArg D.a
  apply List.map_congr_left
  intro y hy
  exact t.spec ⟨i,⟨y,hy⟩⟩

def C.catL (a : (i : ι) → A i → D) (L L' : (i : ι) → List (A i))
    (hl : ∀ i, (L i).length ≤ g.w i) (hl' : ∀ i, (L' i).length ≤ g.w i)
    (cl : C g (fun i => encL (a i) (L i))) (cl' : C g (fun i => encL (a i) (L' i))) :
    C g (fun i => encL (a i) (L i ++ L' i)) := by
  refine ⟨.cat cl.code cl'.code,fun i => ?_⟩
  rw [P.run,cl.spec,cl'.spec]
  have h1 : ((L i).map (a i)).length ≤ g.w i := by simpa using hl i
  have h2 : ((L' i).map (a i)).length ≤ g.w i := by simpa using hl' i
  simp only [encL,D.arr,List.take_of_length_le h1,List.take_of_length_le h2,List.map_append]

def C.single {u : ι → D} (c : C g u) : C g (fun i => D.a [u i]) :=
  ⟨.single c.code,fun i => by rw [P.run,c.spec]⟩

def C.tab (k : ι → ℕ) (f : (i : ι) → Fin (k i) → D)
    (hk : ∀ i, k i ≤ g.w i) (ck : C g (fun i => D.n (k i)))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : (j : κ) → Fin (k (e j))), C h (fun j => D.n (x j).val) →
      C h (fun j => f (e j) (x j))) :
    C g (fun i => D.a (List.ofFn (f i))) := by
  let J := (i : ι) × Fin (k i)
  let e : J → ι := fun j => j.1
  let v : J → D := fun j => D.n j.2.val
  let t := step e (g.shift e v) (fun j => j.2) (g.last e v)
  refine ⟨.tab ck.code t.code,fun i => ?_⟩
  simp only [P.run,ck.spec,D.num,min_eq_left (hk i)]
  apply congrArg D.a
  apply congrArg List.ofFn
  funext j
  exact t.spec ⟨i,j⟩

def C.sel {x : ι → ℕ} {u v : ι → D} (cx : C g (fun i => D.n (x i))) (cu : C g u)
    (cv : C g v) : C g (fun i => if x i = 0 then u i else v i) :=
  ⟨.choose cx.code cu.code cv.code,fun i => by rw [P.run,cx.spec,cu.spec,cv.spec];rfl⟩

def C.getV {m n : ι → ℕ} (u : (i : ι) → Fin (n i) → ZMod (m i))
    (j : (i : ι) → Fin (n i)) (hn : ∀ i, n i ≤ g.w i)
    (cu : C g (fun i => encV (u i))) (cj : C g (fun i => D.n (j i).val)) :
    C g (fun i => D.n (u i (j i)).val) := by
  refine ⟨.idx cu.code cj.code,fun i => ?_⟩
  have ha := (j i).isLt
  have hb := hn i
  simp [P.run,cu.spec,cj.spec,D.arr,D.num,encV,min_eq_left (show (j i).val ≤ g.w i from by omega),ha]

def C.getFn (k : ι → ℕ) (f : (i : ι) → Fin (k i) → D) (x : (i : ι) → Fin (k i))
    (hk : ∀ i, k i ≤ g.w i) (cf : C g (fun i => D.a (List.ofFn (f i))))
    (cx : C g (fun i => D.n (x i).val)) : C g (fun i => f i (x i)) := by
  refine ⟨.idx cf.code cx.code, fun i => ?_⟩
  have ha := (x i).isLt
  have hb := hk i
  simp [P.run,cf.spec,cx.spec,D.arr,D.num,min_eq_left (show (x i).val ≤ g.w i from by omega),
    ha]

def C.flatL (a : (i : ι) → A i → D) (L : (i : ι) → List (List (A i)))
    (hl : ∀ i, (L i).length ≤ g.w i) (hi : ∀ i, ∀ x ∈ L i, x.length ≤ g.w i)
    (cl : C g (fun i => encL (encL (a i)) (L i))) :
    C g (fun i => encL (a i) (L i).flatten) := by
  refine ⟨.flat cl.code,fun i => ?_⟩
  rw [P.run,cl.spec]
  have h1 : ((L i).map (encL (a i))).length ≤ g.w i := by simpa using hl i
  rw [encL,D.arr,List.take_of_length_le h1,List.flatMap_map]
  apply congrArg D.a
  rw [List.map_flatten,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro l hy
  exact List.take_of_length_le (by simpa [encL,D.arr] using hi i l hy)

end Bits
