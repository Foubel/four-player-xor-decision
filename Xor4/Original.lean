import Xor4.Full
/-! The exact intersection statement of Lemma 2 in the original notes.
Only the join of all three partitions is required to be full. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {A B C N : Subgroup G}

theorem replace_bracket [N.Normal] {x y z : G} (h : x⁻¹*y ∈ C) (hz : z ∈ A)
    (le : ⁅C,A⁆ ≤ N) :
    QuotientGroup.mk' N ⁅x,z⁆ = QuotientGroup.mk' N ⁅y,z⁆ := by
  let q := QuotientGroup.mk' N
  have e : q ⁅x⁻¹*y,z⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (le (commutator_mem_commutator h hz))
  change q _ = q _
  calc
    _ = q ⁅x*(x⁻¹*y),z⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul,map_mul,map_mul,map_mul,e]
      simp
    _ = _ := by simp

variable {ι : Type} {R S T : Subgroup (FreeGroup ι)}

theorem fixes_ident [R.Normal] [T.Normal] (hr : Ident R) (s : FreeGroup ι →* FreeGroup ι)
    (fixed : ∀ i j, edge i j ∈ R → s (edge i j) = edge i j)
    (eq : (QuotientGroup.mk' T).comp s = QuotientGroup.mk' T) :
    ∀ x ∈ R, (s x)⁻¹ * x ∈ ⁅T,R⁆ := by
  let q := QuotientGroup.mk' ⁅T,R⁆
  let P := R ⊓ (q.comp s).eqLocus q
  have I : P.Normal := by
    constructor
    intro x hx y
    have e : q (s x) = q x := hx.2
    have hy : (s y)⁻¹ * y ∈ T := QuotientGroup.eq.mp (DFunLike.congr_fun eq y)
    have k := replace_bracket hy hx.1 (le_refl ⁅T,R⁆)
    refine ⟨(inferInstance : R.Normal).conj_mem _ hx.1 _,?_⟩
    change q (s (y*x*y⁻¹)) = q (y*x*y⁻¹)
    have h' : q (s y*x*(s y)⁻¹) = q (y*x*y⁻¹) := by
      simpa only [commutatorElement_def,map_mul,mul_left_inj,q] using k
    simp only [map_mul,map_inv] at h' ⊢
    rw [e]
    exact h'
  have lr : R ≤ P := by
    apply hr P
    intro i j h
    exact ⟨h,congrArg q (fixed _ _ h)⟩
  exact fun x hx => QuotientGroup.eq.mp (lr hx).2


variable [R.Normal] [S.Normal] [T.Normal]
set_option linter.unusedSectionVars false

theorem fixes_pair (hr : Ident R) (hs : Ident S) (s : FreeGroup ι →* FreeGroup ι)
    (fixed : ∀ i j, edge i j ∈ R ⊔ S → s (edge i j) = edge i j)
    (eq : (QuotientGroup.mk' T).comp s = QuotientGroup.mk' T)
    (keep : R ≤ R.comap s) {w : FreeGroup ι} (hw : w ∈ ⁅R,S⁆) :
    (s w)⁻¹ * w ∈ J R S T := by
  let q := QuotientGroup.mk' (J R S T)
  have incl : ⁅R,S⁆ ≤ (q.comp s).eqLocus q := by
    apply commutator_le.mpr
    intro x hx y hy
    change q (s ⁅x,y⁆) = q ⁅x,y⁆
    rw [map_commutatorElement]
    have hX := fixes_ident hr s (fun i j h => fixed i j ((le_sup_left : R ≤ R ⊔ S) h)) eq x hx
    have hY := fixes_ident hs s (fun i j h => fixed i j ((le_sup_right : S ≤ R ⊔ S) h)) eq y hy
    have hsx : s x ∈ R := keep hx
    have jl : ⁅⁅T,S⁆,R⁆ ≤ J R S T := by
      rw [Subgroup.commutator_comm T S,Subgroup.commutator_comm _ R]
      exact le_trans le_sup_left le_sup_left
    have jr : ⁅⁅T,R⁆,S⁆ ≤ J R S T := by
      rw [Subgroup.commutator_comm T R,Subgroup.commutator_comm _ S]
      exact le_trans le_sup_right le_sup_left
    have e : q ⁅s y,s x⁆ = q ⁅y,s x⁆ := replace_bracket hY hsx jl
    calc
      _ = q ⁅s x,y⁆ := by
        simpa only [← map_inv,commutatorElement_inv] using congrArg Inv.inv e
      _ = _ := replace_bracket hX hy jr
  exact QuotientGroup.eq.mp (incl hw)

theorem J_mono {A' B' C' : Subgroup G} (ha : A ≤ A') (hb : B ≤ B') (hc : C ≤ C') :
    J A B C ≤ J A' B' C' :=
  sup_le_sup (sup_le_sup (commutator_mono ha (commutator_mono hb hc))
    (commutator_mono hb (commutator_mono ha hc))) (commutator_mono hc (commutator_mono ha hb))

def Orig (R S T : Subgroup (FreeGroup ι)) : Prop :=
  ∀ w ∈ lower3 (FreeGroup ι), w ∈ ⁅R,S⁆ → w ∈ ⁅R,T⁆ → w ∈ ⁅S,T⁆ → w ∈ J R S T

theorem orig_step (hr : Ident R) (hs : Ident S) (ht : Ident T)
    (join : R ⊔ S ⊔ T = ⊤) (bad : R ⊔ S ≠ ⊤) :
    ∃ L : Subgroup (FreeGroup ι), L.Normal ∧ Ident L ∧ ¬ L ≤ R ⊓ S ⊓ T ∧
      (Orig (R ⊔ L) (S ⊔ L) (T ⊔ L) → Orig R S T) := by
  obtain ⟨i,j,hi,hij,c⟩ := separating bad ht
  have hc : edge i j ∈ T := by
    rcases c with h|h
    · exact False.elim (bad ((sup_eq_left.mpr h).symm.trans join))
    exact h
  let L := normalClosure {edge i j}
  refine ⟨L,inferInstance,Ident.single _ _,?_,?_⟩
  · intro l
    have he : edge i j ∈ L := subset_normalClosure (Set.mem_singleton _)
    exact hij ((le_sup_left : R ≤ R ⊔ S) (l he).1.1)
  intro H w hw wr ws wt
  have hR : R ≤ R ⊔ L := le_sup_left
  have hS : S ≤ S ⊔ L := le_sup_left
  have hT : T ≤ T ⊔ L := le_sup_left
  have hw' := H w hw (commutator_mono hR hS wr) (commutator_mono hR hT ws)
    (commutator_mono hS hT wt)
  obtain ⟨s,h,_,fix,e⟩ := contraction (hr.join hs) hi hij
  have k := h R hr (Or.inl le_sup_left)
  have eq := fixes_pair hr hs s fix (e T hc) (hR.trans k) wr
  have K : (J (R ⊔ L) (S ⊔ L) (T ⊔ L)).map s ≤ J R S T := by
    rw [J_map]
    exact J_mono (map_le_iff_le_comap.mpr k)
      (map_le_iff_le_comap.mpr (h S hs (Or.inl le_sup_right)))
      (map_le_iff_le_comap.mpr (h T ht (Or.inr hc)))
  have sw : s w ∈ J R S T := K ⟨w,hw',rfl⟩
  simpa using (J R S T).mul_mem sw eq


theorem orig_rot (h : Orig R S T) : Orig T R S := by
  intro w hw wr ws wt
  rw [← J_rot]
  rw [Subgroup.commutator_comm] at wr ws
  exact h w hw wt wr ws

theorem orig_reduce (hr : Ident R) (hs : Ident S) (ht : Ident T)
    (join : R ⊔ S ⊔ T = ⊤) :
    ((R ⊔ S = ⊤) ∧ (R ⊔ T = ⊤) ∧ (S ⊔ T = ⊤)) ∨
    ∃ L : Subgroup (FreeGroup ι), L.Normal ∧ Ident L ∧ ¬ L ≤ R ⊓ S ⊓ T ∧
      (Orig (R ⊔ L) (S ⊔ L) (T ⊔ L) → Orig R S T) := by
  by_cases a : R ⊔ S = ⊤
  · by_cases b : R ⊔ T = ⊤
    · by_cases c : S ⊔ T = ⊤
      · exact Or.inl ⟨a,b,c⟩
      obtain ⟨L,h1,h2,h3,h4⟩ := orig_step hs ht hr (by rw [sup_comm _ R,←sup_assoc]; exact join) c
      refine Or.inr ⟨L,h1,h2,?_,fun h => orig_rot (h4 (orig_rot (orig_rot h)))⟩
      rwa [inf_assoc,inf_comm R]
    have b' : T ⊔ R ≠ ⊤ := by rwa [sup_comm]
    obtain ⟨L,h1,h2,h3,h4⟩ := orig_step ht hr hs (by rw [sup_assoc,sup_comm T]; exact join) b'
    refine Or.inr ⟨L,h1,h2,?_,fun h => orig_rot (orig_rot (h4 (orig_rot h)))⟩
    rwa [inf_assoc T,inf_comm T] at h3
  exact Or.inr (orig_step hr hs ht join a)

theorem lemma_two_loop [Fintype ι] (hr : Ident R) (hs : Ident S) (ht : Ident T)
    (join : R ⊔ S ⊔ T = ⊤) (n : ℕ) (hn : (missing (R ⊓ S ⊓ T)).card = n) :
    Orig R S T := by
  induction n using Nat.strong_induction_on generalizing R S T with
  | h n ih =>
    rcases orig_reduce hr hs ht join with ⟨a,b,c⟩|⟨L,_,hl,hne,hk⟩
    · intro w hw h₁ h₂ h₃
      exact intersection hr.free hs.free ht.free a b c hw
        (commutator_le_left _ _ h₁) (commutator_le_right _ _ h₁) (commutator_le_right _ _ h₂)
    apply hk
    have H : ¬ ∀ i j, edge i j ∈ L → edge i j ∈ R ⊓ S ⊓ T :=
      fun h => hne (hl (R ⊓ S ⊓ T) h)
    push Not at H
    obtain ⟨i,j,e,f⟩ := H
    have left (A : Subgroup (FreeGroup ι)) : A ≤ A ⊔ L := le_sup_left
    have right (A : Subgroup (FreeGroup ι)) : edge i j ∈ A ⊔ L :=
      (le_sup_right : L ≤ A ⊔ L) e
    have drop := fewer (inf_le_inf (inf_le_inf (left R) (left S)) (left T)) f
      ⟨⟨right R,right S⟩,right T⟩
    rw [hn] at drop
    have big := sup_le_sup (sup_le_sup (left R) (left S)) (left T)
    rw [join] at big
    exact ih _ drop (hr.join hl) (hs.join hl) (ht.join hl) (top_unique big) rfl

/-- Intersection lemma of Section 2, including disconnected pair projections. -/
theorem lemma_two [Fintype ι] (hr : Ident R) (hs : Ident S) (ht : Ident T)
    (join : R ⊔ S ⊔ T = ⊤) :
    ⁅R,S⁆ ⊓ ⁅S,T⁆ ⊓ ⁅R,T⁆ ⊓ lower3 (FreeGroup ι) ≤ J R S T :=
  fun w h => lemma_two_loop hr hs ht join _ rfl w h.2 h.1.1.1 h.1.2 h.1.1.2

#print axioms lemma_two
end Xor4
