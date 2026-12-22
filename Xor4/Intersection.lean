import Xor4.Colour
/-! Class-three intersection for three normal subgroups with pairwise full joins.
No connectivity assumption on the pairs of readers in the original problem. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

/-- The factor group is free of finite rank. -/
def FreeQuot (A : Subgroup G) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : G →* FreeGroup ι), Function.Surjective p ∧ p.ker = A

/-- Symmetric triple commutator. -/
abbrev J (A B C : Subgroup G) :=
  ⁅A,⁅B,C⁆⁆ ⊔ ⁅B,⁅A,C⁆⁆ ⊔ ⁅C,⁅A,B⁆⁆

abbrev side (B C : Subgroup G) := ⁅(⊤ : Subgroup G), ⁅B,C⁆⁆

theorem section_in {ι : Type} (p : G →* FreeGroup ι) (hp : Function.Surjective p)
    (B : Subgroup G) (h : p.ker ⊔ B = ⊤) :
    ∃ b : FreeGroup ι →* G, (∀ t, p (b t) = t) ∧ (∀ t, b t ∈ B) := by
  have H : ∀ i, ∃ b ∈ B, p b = FreeGroup.of i := by
    intro i
    obtain ⟨x,hx⟩ := hp (FreeGroup.of i)
    obtain ⟨y,hy,b,hb,rfl⟩ := mem_sup_of_normal_left.mp (show x ∈ p.ker ⊔ B by rw [h]; trivial)
    exact ⟨b,hb,by simpa [MonoidHom.mem_ker.mp hy] using hx⟩
  choose v hv he using H
  refine ⟨FreeGroup.lift v, ?_, ?_⟩
  · intro t
    induction t using FreeGroup.induction_on with
    | of i => simp [he]
    | one => simp
    | inv_of i h => simp [he]
    | mul x y h e => simp [h,e]
  · intro t
    induction t using FreeGroup.induction_on with
    | of i => simpa using hv i
    | one => simp
    | inv_of i h => simpa using h
    | mul x y h e => rw [map_mul]; exact B.mul_mem h e

variable {A B C : Subgroup G} [A.Normal] [B.Normal] [C.Normal]
set_option linter.unusedSectionVars false

theorem J_le_A : J A B C ≤ A :=
  sup_le (sup_le (commutator_le_left _ _)
    ((commutator_le_right _ _).trans (commutator_le_left _ _)))
    ((commutator_le_right _ _).trans (commutator_le_left _ _))

theorem J_swap : J A B C = J B A C := by
  unfold J
  rw [Subgroup.commutator_comm A B, sup_comm (⁅A,⁅B,C⁆⁆ : Subgroup G)]

theorem J_rot : J A B C = J C A B := by
  unfold J
  rw [Subgroup.commutator_comm C B, Subgroup.commutator_comm C A]
  ac_rfl

theorem J_le_B : J A B C ≤ B := by rw [J_swap]; exact J_le_A
theorem J_le_C : J A B C ≤ C := by rw [J_rot]; exact J_le_A

theorem J_map (f : G →* H) :
    (J A B C).map f = J (A.map f) (B.map f) (C.map f) := by
  simp only [J,Subgroup.map_sup,Subgroup.map_commutator]

theorem J_le_lower3 : J A B C ≤ lower3 G :=
  sup_le (sup_le (commutator_mono le_top (commutator_mono le_top le_top))
    (commutator_mono le_top (commutator_mono le_top le_top)))
    (commutator_mono le_top (commutator_mono le_top le_top))

theorem side_le_A : side A B ≤ A :=
  (commutator_le_right _ _).trans (commutator_le_left _ _)

theorem side_le_B : side A B ≤ B :=
  (commutator_le_right _ _).trans (commutator_le_right _ _)

theorem sides_cover (hab : A ⊔ B = ⊤) (hac : A ⊔ C = ⊤) (hbc : B ⊔ C = ⊤) :
    lower3 G ≤ side B C ⊔ side A C ⊔ side A B := by
  have h : ⁅(⊤ : Subgroup G), ⊤⁆ = ⁅B,C⁆ ⊔ ⁅A,C⁆ ⊔ ⁅A,B⁆ := by
    calc
      _ = ⁅A ⊔ B,(⊤ : Subgroup G)⁆ := by rw [hab]
      _ = ⁅A,B ⊔ C⁆ ⊔ ⁅B,A ⊔ C⁆ := by rw [commutator_sup_right, hbc, hac]
      _ = ⁅B,C⁆ ⊔ ⁅A,C⁆ ⊔ ⁅A,B⁆ := by
        rw [commutator_sup_left,commutator_sup_left,Subgroup.commutator_comm B A]
        simp only [sup_comm,sup_left_comm,sup_left_idem]
  have e : lower3 G ≤ ⁅(⊤ : Subgroup G), ⁅B,C⁆ ⊔ ⁅A,C⁆ ⊔ ⁅A,B⁆⁆ :=
    commutator_mono le_rfl h.le
  rw [commutator_sup_left,commutator_sup_left] at e
  exact e

theorem side_injective (fa : FreeQuot A) (hab : A ⊔ B = ⊤) (hac : A ⊔ C = ⊤)
    (kill : J A B C ≤ ⊥) {g : G} (hg : g ∈ side B C) (ha : g ∈ A) : g = 1 := by
  obtain ⟨ι, fi, p, hp, rfl⟩ := fa
  obtain ⟨b,pb,inB⟩ := section_in p hp B hab
  obtain ⟨c,pc,inC⟩ := section_in p hp C hac
  let D : Colours p B C := ⟨b,c,pb,pc,inB,inC,
    le_trans (le_trans le_sup_left le_sup_left) kill,
    le_trans (le_trans le_sup_right le_sup_left) kill,
    le_trans le_sup_right kill⟩
  exact D.injective_piece hg ha

theorem residual (fa : FreeQuot A) (fb : FreeQuot B) (fc : FreeQuot C)
    (hab : A ⊔ B = ⊤) (hac : A ⊔ C = ⊤) (hbc : B ⊔ C = ⊤)
    (kill : J A B C ≤ ⊥) {g : G} (hg : g ∈ lower3 G)
    (ha : g ∈ A) (hb : g ∈ B) (hc : g ∈ C) : g = 1 := by
  obtain ⟨d,hd,z,hz,rfl⟩ := mem_sup_of_normal_right.mp (sides_cover hab hac hbc hg)
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp hd
  have ex := side_injective fa hab hac kill hx
    ((A.mul_mem_cancel_right (side_le_A hz)).mp ha |>
      (A.mul_mem_cancel_right (side_le_A hy)).mp)
  subst x
  rw [one_mul] at hb hc ⊢
  have ey := side_injective fb ((sup_comm B A).trans hab) hbc
    (by rw [← J_swap]; exact kill) hy ((B.mul_mem_cancel_right (side_le_B hz)).mp hb)
  subst y
  rw [one_mul] at hc ⊢
  exact side_injective fc ((sup_comm C A).trans hac) ((sup_comm C B).trans hbc)
    (by rw [← J_rot]; exact kill) hz hc


theorem FreeQuot.factor (fa : FreeQuot A) {N : Subgroup G} [N.Normal] (hn : N ≤ A) :
    FreeQuot (A.map (QuotientGroup.mk' N)) := by
  obtain ⟨ι,fi,p,hp,rfl⟩ := fa
  refine ⟨ι,fi,QuotientGroup.lift N p hn, ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hp y
    exact ⟨QuotientGroup.mk' N x, hx⟩
  · ext y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨z,hz,h⟩
      rw [← h]
      exact hz

theorem lower3_map_le (f : G →* H) : (lower3 G).map f ≤ lower3 H := by
  simp only [lower3,Subgroup.map_commutator]
  exact commutator_mono le_top (commutator_mono le_top le_top)

theorem lower3_map (f : G →* H) (hf : Function.Surjective f) :
    (lower3 G).map f = lower3 H := by
  simp only [lower3,Subgroup.map_commutator,map_top_of_surjective f hf]

/-- The reduced intersection theorem actually works for arbitrary ambient groups. -/
theorem intersection (fa : FreeQuot A) (fb : FreeQuot B) (fc : FreeQuot C)
    (hab : A ⊔ B = ⊤) (hac : A ⊔ C = ⊤) (hbc : B ⊔ C = ⊤)
    {g : G} (hg : g ∈ lower3 G) (ha : g ∈ A) (hb : g ∈ B) (hc : g ∈ C) :
    g ∈ J A B C := by
  let q := QuotientGroup.mk' (J A B C)
  have hq := QuotientGroup.mk'_surjective (J A B C)
  let : (A.map q).Normal := Subgroup.Normal.map inferInstance q hq
  let : (B.map q).Normal := Subgroup.Normal.map inferInstance q hq
  let : (C.map q).Normal := Subgroup.Normal.map inferInstance q hq
  have K : J (A.map q) (B.map q) (C.map q) ≤ ⊥ := by
    rw [← J_map]
    rintro _ ⟨x,hx,rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr hx
  have ab : A.map q ⊔ B.map q = ⊤ := by
    rw [← Subgroup.map_sup,hab,map_top_of_surjective q hq]
  have ac : A.map q ⊔ C.map q = ⊤ := by
    rw [← Subgroup.map_sup,hac,map_top_of_surjective q hq]
  have bc : B.map q ⊔ C.map q = ⊤ := by
    rw [← Subgroup.map_sup,hbc,map_top_of_surjective q hq]
  apply (QuotientGroup.eq_one_iff g).mp
  exact residual (fa.factor J_le_A) (fb.factor J_le_B) (fc.factor J_le_C)
    ab ac bc K (lower3_map_le q ⟨g,hg,rfl⟩) ⟨g,ha,rfl⟩ ⟨g,hb,rfl⟩ ⟨g,hc,rfl⟩

#print axioms intersection
end Xor4

