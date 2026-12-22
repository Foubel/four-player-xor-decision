import Xor4.Gluing
import Mathlib.GroupTheory.FreeGroup.Reduce
/-! Reduction profiles, read right to left. The first processed letter is
the most significant bit. Copy the opener at each pop. -/
namespace Xor4.Communication
open Xor4.Quantum
noncomputable section
open scoped Classical
variable {E A B F : Type}
abbrev Word (E : Type) := List (E × Bool)

def pop (q : E → A) (a : E × Bool) : Word E → Prop
  | [] => False
  | b :: _ => q a.1 = q b.1 ∧ a.2 = !b.2

def stk (q : E → A) : Word E → Word E
  | [] => []
  | a :: w => if pop q a (stk q w) then (stk q w).tail else a :: stk q w

def code (q : E → A) : Word E → ℕ
  | [] => 1
  | a :: w => 2 * code q w + if pop q a (stk q w) then 0 else 1

theorem code_pos (q : E → A) (w : Word E) : 0 < code q w := by
  induction w with
  | nil => simp [code]
  | cons a w h => rw [code]; omega

theorem tie (q : E → A) (p : E → B) (a : E × Bool) (w : Word E)
    (h : code q (a :: w) = code p (a :: w)) :
    code q w = code p w ∧ (pop q a (stk q w) ↔ pop p a (stk p w)) := by
  rw [code,code] at h
  split_ifs at h <;> first | omega | exact ⟨by omega,by tauto⟩

theorem same_stack (q : E → A) (p : E → B) (w : Word E)
    (h : code q w = code p w) : stk q w = stk p w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨e,k⟩ := tie q p a w h
    rw [stk,stk]
    by_cases b : pop q a (stk q w)
    · rw [ite_eq_left b,ite_eq_left (k.mp b),ih e]
    · rw [ite_eq_right b,ite_eq_right (mt k.mpr b),ih e]

@[simp] theorem project_cons (p : E → F) (a : E × Bool) (w : Word E) :
    projectWord p (a :: w) = (p a.1,a.2) :: projectWord p w := rfl

theorem pop_proj (q : F → A) (p : E → F) (a : E × Bool) (w : Word E) :
    pop q (p a.1,a.2) (projectWord p w) ↔ pop (fun x => q (p x)) a w := by
  cases w <;> rfl

theorem stk_proj (q : F → A) (p : E → F) (w : Word E) :
    stk q (projectWord p w) = projectWord p (stk (fun x => q (p x)) w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [project_cons,stk,ih,stk]
    simp only [pop_proj]
    split
    · simp [projectWord]
    · rfl

theorem code_proj (q : F → A) (p : E → F) (w : Word E) :
    code q (projectWord p w) = code (fun x => q (p x)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [project_cons,code,code,ih,stk_proj]
    simp only [pop_proj]

theorem reduce_proj (q : E → A) (w : Word E) :
    FreeGroup.reduce (projectWord q w) = projectWord q (stk q w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [project_cons,FreeGroup.reduce.cons,ih,stk]
    cases stk q w with
    | nil => simp [projectWord,pop]
    | cons b s =>
      simp only [project_cons,pop,List.tail_cons]
      by_cases e : q a.1 = q b.1 ∧ a.2 = !b.2 <;> simp [e]

theorem eval_proj (q : E → A) (w : Word E) :
    evaluate (fun e => FreeGroup.of (q e)) w = FreeGroup.mk (projectWord q w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evaluate_cons,ih,project_cons]
    rcases a with ⟨x,b⟩
    cases b <;> rfl

theorem stk_empty (q : E → A) (w : Word E)
    (h : evaluate (fun e => FreeGroup.of (q e)) w = 1) : stk q w = [] := by
  rw [eval_proj,FreeGroup.one_eq_mk] at h
  have hh := FreeGroup.reduce.sound h
  rw [reduce_proj,FreeGroup.reduce_nil] at hh
  simpa [projectWord] using hh


def new (q : E → A) (a : E × Bool) (s : Word E) : E × Bool :=
  if pop q a s then ((s.headD a).1,a.2) else a

def pairs (q : E → A) : Word E → Word (E × E)
  | [] => []
  | a :: w => ((a.1,(new q a (stk q w)).1),a.2) :: pairs q w

def copied (q : E → A) (w : Word E) := projectWord Prod.snd (pairs q w)

@[simp] theorem new_sign (q : E → A) (a : E × Bool) (s : Word E) : (new q a s).2 = a.2 := by
  unfold new
  split <;> rfl

theorem copied_cons (q : E → A) (a : E × Bool) (w : Word E) :
    copied q (a :: w) = new q a (stk q w) :: copied q w := by
  simp only [copied,pairs,project_cons]
  rw [← new_sign q a (stk q w)]

theorem orig_pairs (q : E → A) (w : Word E) : projectWord Prod.fst (pairs q w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pairs,project_cons,ih]

theorem pop_new (q : E → A) (p : E → B) (a : E × Bool) (w : Word E) (h : pop q a w) :
    pop p (new q a w) w := by
  rw [new,ite_eq_left h]
  cases w with
  | nil => exact False.elim h
  | cons b w => exact ⟨rfl,h.2⟩

theorem eval_copy (q : E → A) (w : Word E) :
    evaluate FreeGroup.of (copied q w) = evaluate FreeGroup.of (stk q w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [copied_cons,evaluate_cons,ih,stk,new]
    split
    · rename_i h
      cases he : stk q w with
      | nil => rw [he] at h; exact False.elim h
      | cons b s =>
        rw [he] at h
        rw [evaluate_cons,← mul_assoc]
        have e : a.2 = !b.2 := h.2
        simp only [List.headD_cons,List.tail_cons,signed,e]
        cases b.2 <;> simp
    · rw [evaluate_cons]

theorem mem_stack (q : E → A) (w : Word E) : stk q w ⊆ w := by
  induction w with
  | nil => exact List.Subset.refl _
  | cons a w ih =>
    rw [stk]
    split
    · exact fun _ h => List.mem_cons_of_mem _ (ih (List.mem_of_mem_tail h))
    · exact List.cons_subset_cons _ ih

theorem pair_spec (q : E → A) (p : E → B) (w : Word E) (h : code q w = code p w) :
    ∀ a ∈ pairs q w, a.1.2 ∈ w.map Prod.fst ∧ p a.1.1 = p a.1.2 := by
  induction w with
  | nil => simp [pairs]
  | cons a w ih =>
    obtain ⟨e,k⟩ := tie q p a w h
    intro b hb
    rw [pairs] at hb
    rcases List.mem_cons.mp hb with rfl|u
    · change (new q a (stk q w)).1 ∈ _ ∧ p a.1 = p (new q a (stk q w)).1
      rw [new]
      split
      · rename_i hpop
        have hpp := k.mp hpop
        rw [← same_stack q p w e] at hpp
        cases hh : stk q w with
        | nil => rw [hh] at hpop; exact False.elim hpop
        | cons b s =>
          rw [hh] at hpp
          have hmem : b ∈ stk q w := by rw [hh]; simp
          exact ⟨List.mem_map.mpr ⟨b,List.mem_cons_of_mem _ (mem_stack q w hmem),rfl⟩,hpp.1⟩
      · exact ⟨List.mem_map.mpr ⟨a,List.mem_cons_self,rfl⟩,rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih e b u).1,(ih e b u).2⟩


theorem compare_copy (q : E → A) (p : E → B) (w : Word E) :
    code p (copied q w) < code q w ∨
    (code p (copied q w) = code q w ∧ stk p (copied q w) = stk q w ∧ code q w ≤ code p w) := by
  induction w with
  | nil => exact Or.inr ⟨rfl,rfl,le_rfl⟩
  | cons a w ih =>
    rw [copied_cons]
    rcases ih with strict|⟨tie',same,le⟩
    · left
      rw [code,code]
      split_ifs <;> omega
    by_cases h : pop q a (stk q w)
    · have hp := pop_new q p a _ h
      right
      rw [code,code,code,stk,stk,same,ite_eq_left h,ite_eq_left h,ite_eq_left hp,ite_eq_left hp]
      exact ⟨by omega,rfl,by omega⟩
    have e : new q a (stk q w) = a := ite_eq_right h
    rw [e]
    by_cases h' : pop p a (stk q w)
    · left
      rw [code,code,same,ite_eq_left h',ite_eq_right h]
      omega
    right
    rw [code,code,code,stk,stk,same,ite_eq_right h,ite_eq_right h,ite_eq_right h',ite_eq_right h']
    refine ⟨by omega,rfl,?_⟩
    rcases le.eq_or_lt with he|hl
    · rw [← same_stack q p w he,ite_eq_right h',he]
    split <;> omega

/-- A rank that decreases for both copies of every remaining reader. -/
def descent : Descent where
  rank := @code
  pos := @code_pos
  step := by
    intro E I A _ _ q w m hw _ hb
    obtain ⟨j,hj⟩ := hb
    refine ⟨pairs (q j) w,orig_pairs _ _,?_,?_,?_⟩
    · change evaluate FreeGroup.of (copied (q j) w) = 1
      rw [eval_copy,stk_empty _ _ (hw j)]
      rfl
    · intro a ha
      exact ⟨(pair_spec _ _ w (rfl : code (q j) w = _) a ha).1,
        fun i hi => (pair_spec _ _ w (hj.trans hi.symm) a ha).2⟩
    · intro i hi
      rw [← code_proj (q i) Prod.fst,← code_proj (q i) Prod.snd,orig_pairs]
      refine ⟨hi,?_⟩
      rcases compare_copy (q j) (q i) w with h|⟨_,_,h⟩
      · exact hj ▸ h
      · omega

#print axioms descent
end
end Xor4.Communication
