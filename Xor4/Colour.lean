import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! A two-colour argument for the commutator intersection problem. -/
namespace Xor4
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {ι : Type*}

abbrev tri (x y z : G) := ⁅x, ⁅y,z⁆⁆
abbrev lower3 (G : Type*) [Group G] := ⁅(⊤ : Subgroup G), ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆

structure Colours (p : G →* FreeGroup ι) (B C : Subgroup G) where
  b : FreeGroup ι →* G
  c : FreeGroup ι →* G
  pb : ∀ t, p (b t) = t
  pc : ∀ t, p (c t) = t
  inB : ∀ t, b t ∈ B
  inC : ∀ t, c t ∈ C
  aBC : ⁅p.ker, ⁅B,C⁆⁆ ≤ ⊥
  bAC : ⁅B, ⁅p.ker,C⁆⁆ ≤ ⊥
  cAB : ⁅C, ⁅p.ker,B⁆⁆ ≤ ⊥

namespace Colours
variable {p : G →* FreeGroup ι} {B C : Subgroup G} [B.Normal] [C.Normal]
variable (D : Colours p B C)
set_option linter.unusedSectionVars false

include D in
theorem swapL {x y z : G} (h : p x = p y) (hz : z ∈ ⁅B,C⁆) :
    ⁅x,z⁆ = ⁅y,z⁆ := by
  have ha : y⁻¹*x ∈ p.ker := by simp [MonoidHom.mem_ker, h]
  have e : ⁅y⁻¹*x,z⁆ = 1 := D.aBC (commutator_mem_commutator ha hz)
  calc
    _ = ⁅y*(y⁻¹*x),z⁆ := by simp
    _ = _ := by rw [commutatorElement_mul_left_eq_conj_mul,e]; simp

theorem swapR_aux {A L : Subgroup G} {x y z : G}
    (h : x⁻¹*y ∈ L) (hz : z ∈ A) (hl : ⁅A,L⁆ ≤ ⊥) :
    ⁅z,x⁆ = ⁅z,y⁆ := by
  have e : ⁅z,x⁻¹*y⁆ = 1 := hl (commutator_mem_commutator hz h)
  calc
    _ = ⁅z,x*(x⁻¹*y)⁆ := by rw [commutatorElement_mul_right_eq_mul_conj,e]; simp
    _ = _ := by simp

theorem same_left {L : Subgroup G} [L.Normal] {x y z : G}
    (h : p x = p y) (hz : z ∈ L) :
    ⁅x,z⁆⁻¹ * ⁅y,z⁆ ∈ ⁅p.ker,L⁆ := by
  have ha : x⁻¹*y ∈ p.ker := by simp [MonoidHom.mem_ker,h]
  have hv := commutator_mem_commutator ha hz
  have hm := (inferInstance : (⁅p.ker,L⁆ : Subgroup G).Normal).conj_mem _ hv (⁅x,z⁆⁻¹ * x)
  convert hm using 1
  simp only [commutatorElement_def]
  group

theorem same_right {L : Subgroup G} [L.Normal] {x y z : G}
    (h : p x = p y) (hz : z ∈ L) :
    ⁅z,x⁆⁻¹ * ⁅z,y⁆ ∈ ⁅p.ker,L⁆ := by
  have ha : x⁻¹*y ∈ p.ker := by simp [MonoidHom.mem_ker,h]
  have hv := commutator_mem_commutator ha hz
  have hm := (inferInstance : (⁅p.ker,L⁆ : Subgroup G).Normal).conj_mem _
    ((⁅p.ker,L⁆ : Subgroup G).inv_mem hv) x
  convert hm using 1
  simp only [commutatorElement_def]
  group

def mixed (x y z : FreeGroup ι) : G := tri (D.b x) (D.b y) (D.c z)

theorem mix_eq (x y z : FreeGroup ι) :
    D.mixed x y z = tri (D.c x) (D.b y) (D.c z) :=
  D.swapL ((D.pb x).trans (D.pc x).symm) (commutator_mem_commutator (D.inB y) (D.inC z))

theorem mix_bcc (x y z : FreeGroup ι) :
    D.mixed x y z = tri (D.b x) (D.c y) (D.c z) :=
  swapR_aux (same_left ((D.pb y).trans (D.pc y).symm) (D.inC z)) (D.inB x) D.bAC

theorem mix_bcb (x y z : FreeGroup ι) :
    D.mixed x y z = tri (D.b x) (D.c y) (D.b z) :=
  (D.mix_bcc x y z).trans (swapR_aux (same_right ((D.pc z).trans (D.pb z).symm)
    (D.inC y)) (D.inB x) D.bAC)

theorem mix_cbb (x y z : FreeGroup ι) :
    D.mixed x y z = tri (D.c x) (D.b y) (D.b z) :=
  (D.mix_eq x y z).trans (swapR_aux (same_right ((D.pc z).trans (D.pb z).symm)
    (D.inB y)) (D.inC x) D.cAB)

theorem mix_ccb (x y z : FreeGroup ι) :
    D.mixed x y z = tri (D.c x) (D.c y) (D.b z) :=
  (D.mix_cbb x y z).trans (swapR_aux (same_left ((D.pb y).trans (D.pc y).symm)
    (D.inB z)) (D.inC x) D.cAB)

theorem mixed_same (x : FreeGroup ι) : D.mixed x x x = 1 := by
  rw [D.mix_cbb]; simp [tri]


open FreeGroup
/-- The nonmonochromatic nested commutators on a finite subalphabet. -/
inductive Atom (s : Finset ι) : G → Prop where
  | basic (i j k : ι) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
      Atom s (D.mixed (of i) (of j) (of k))
  | outer (i : ι) (n : ℤ) (hi : i ∈ s) {g : G} (hg : Atom s g) :
      Atom s ⁅D.b (of i) ^ n, g⁆

def block (s : Finset ι) := closure {g | D.Atom s g}

theorem atom_ideals {s : Finset ι} {g : G} (hg : D.Atom s g) :
    g ∈ ⁅B,C⁆ ∧ g ∈ ⁅B,B⁆ := by
  induction hg with
  | basic i j k _ _ _ =>
    have h := commutator_mem_commutator (D.inB (of j)) (D.inC (of k))
    exact ⟨commutator_le_right B ⁅B,C⁆ (commutator_mem_commutator (D.inB (of i)) h),
      commutator_mem_commutator (D.inB (of i)) (commutator_le_left B C h)⟩
  | outer i n _ _ ih =>
    have h := B.zpow_mem (D.inB (of i)) n
    exact ⟨commutator_le_right B ⁅B,C⁆ (commutator_mem_commutator h ih.1),
      commutator_le_right B ⁅B,B⁆ (commutator_mem_commutator h ih.2)⟩

theorem block_le (s : Finset ι) : D.block s ≤ ⁅B,C⁆ := by
  apply (closure_le _).mpr
  exact fun _ h => (D.atom_ideals h).1

theorem to_b {g : G} (hg : g ∈ ⁅B,B⁆) : g⁻¹ * D.b (p g) ∈ ⁅p.ker,B⁆ := by
  let q := QuotientGroup.mk' ⁅p.ker,B⁆
  have H : ⁅B,B⁆ ≤ q.eqLocus ((q.comp D.b).comp p) := by
    refine commutator_le.mpr (fun x hx y hy => ?_)
    change q ⁅x,y⁆ = q (D.b (p ⁅x,y⁆))
    rw [map_commutatorElement p,map_commutatorElement D.b]
    have hx' := QuotientGroup.eq.mpr (same_left (D.pb (p x)).symm hy)
    have hy' := QuotientGroup.eq.mpr (same_right (D.pb (p y)).symm (D.inB (p x)))
    exact hx'.trans hy'
  exact QuotientGroup.eq.mp (show q g = q (D.b (p g)) from H hg)

variable [DecidableEq ι]

def sectionAt (z : ι) := FreeGroup.lift fun i : ι =>
  if i = z then D.c (of i) else D.b (of i)

def dropAt (z : ι) := FreeGroup.lift fun i : ι =>
  if i = z then (1 : FreeGroup ι) else of i

theorem section_spec (z : ι) (u : FreeGroup ι) : p (D.sectionAt z u) = u := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of i => simp only [sectionAt, lift_apply_of]; split <;> simp [D.pc, D.pb]
  | inv_of _ h => simp [h]
  | mul _ _ h h' => simp [h,h']

def crossing (z : ι) : Subgroup G :=
  ⁅B,C⁆ ⊓ (MonoidHom.id G).eqLocus ((D.sectionAt z).comp p) ⊓ ((dropAt z).comp p).ker

theorem crossing_iff {z : ι} {g : G} : g ∈ D.crossing z ↔
    (g ∈ ⁅B,C⁆ ∧ g = D.sectionAt z (p g)) ∧ dropAt z (p g) = 1 := Iff.rfl

instance normal_crossing (z : ι) : (D.crossing z).Normal := by
  constructor
  intro g hg t
  obtain ⟨⟨hbc,hd⟩,he⟩ := D.crossing_iff.mp hg
  refine D.crossing_iff.mpr ⟨⟨(inferInstance : (⁅B,C⁆ : Subgroup G).Normal).conj_mem _ hbc t,?_⟩,?_⟩
  · have eq := D.swapL (D.section_spec z (p t)).symm hbc
    rw [commutatorElement_def,commutatorElement_def] at eq
    have e := mul_right_cancel eq
    rw [_root_.map_mul,_root_.map_mul,_root_.map_inv,_root_.map_mul,_root_.map_mul,_root_.map_inv,e]
    exact congrArg (fun x => D.sectionAt z (p t) * x * (D.sectionAt z (p t))⁻¹) hd
  · simp [he]


theorem old_atom {z : ι} {s : Finset ι} (hz : z ∉ s) {g : G} (hg : D.Atom s g) :
    dropAt z (p g) = p g ∧ D.sectionAt z (p g) = D.b (p g) := by
  have ne : ∀ i ∈ s, i ≠ z := fun _ h e => hz (e ▸ h)
  induction hg with
  | basic i j k hi hj hk =>
    simp [mixed, tri, map_commutatorElement, D.pb, D.pc, dropAt, sectionAt,
      ne i hi, ne j hj, ne k hk]
  | outer i n hi _ ih =>
    simp only [map_commutatorElement, map_zpow, D.pb, ih.1, ih.2]
    simp [dropAt, sectionAt, ne i hi]

theorem split_atom {z : ι} {s : Finset ι} (hz : z ∉ s) {g : G}
    (hg : D.Atom (insert z s) g) : g ∈ D.crossing z ∨ D.Atom s g := by
  have ne : ∀ i ∈ s, i ≠ z := fun _ h e => hz (e ▸ h)
  induction hg with
  | basic i j k hi hj hk =>
    have H := (D.atom_ideals (Atom.basic i j k hi hj hk)).1
    rcases Finset.mem_insert.mp hi with rfl | hi <;>
      rcases Finset.mem_insert.mp hj with rfl | hj <;>
      rcases Finset.mem_insert.mp hk with rfl | hk
    · left; rw [D.mixed_same]; exact one_mem _
    all_goals try exact Or.inr (Atom.basic _ _ _ hi hj hk)
    all_goals
      left
      apply D.crossing_iff.mpr
      refine ⟨⟨H,?_⟩,?_⟩
      all_goals
        have pd : ∀ x y w, p (D.mixed x y w) = tri x y w := by
          intros; simp [mixed,tri,map_commutatorElement,D.pb,D.pc]
        simp only [pd]
        simp (disch := assumption) only [dropAt, sectionAt, tri, map_commutatorElement, lift_apply_of, ne, ite_true, ite_false, commutatorElement_one_left, commutatorElement_one_right]
        try first | rfl | apply D.mix_bcc | apply D.mix_bcb | apply D.mix_cbb |
            apply D.mix_ccb | apply D.mix_eq
  | @outer i n hi g hg ih =>
    rcases ih with hc | ho
    · exact Or.inl (commutator_le_right (⊤ : Subgroup G) (D.crossing z)
        (commutator_mem_commutator (mem_top _) hc))
    rcases Finset.mem_insert.mp hi with rfl | hi
    · left
      obtain ⟨hbc,hbb⟩ := D.atom_ideals ho
      obtain ⟨_,he⟩ := D.old_atom hz ho
      apply D.crossing_iff.mpr
      refine ⟨⟨commutator_le_right (⊤ : Subgroup G) ⁅B,C⁆
        (commutator_mem_commutator (mem_top _) hbc), ?_⟩,?_⟩
      · simp only [map_commutatorElement,map_zpow,D.pb,he]
        simp only [sectionAt, lift_apply_of, ite_true]
        refine (D.swapL (y := D.c (of i) ^ n) ?_ hbc).trans ?_
        · simp [D.pc,D.pb]
        · exact swapR_aux (D.to_b hbb) (C.zpow_mem (D.inC _) _) D.cAB
      · simp [dropAt,map_commutatorElement,D.pb]
    · exact Or.inr (Atom.outer i n hi ho)


theorem strip (s : Finset ι) {g : G} (hg : g ∈ D.block s) (h : p g = 1) : g = 1 := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have H : D.block ∅ ≤ ⊥ := by
      apply (closure_le _).mpr
      intro x hx
      cases (show D.Atom ∅ x from hx) with
      | basic i _ _ hi => simp at hi
      | outer i n hi => simp at hi
    exact H hg
  | insert z s hz ih =>
    have H : D.block (insert z s) ≤ D.crossing z ⊔ D.block s := by
      apply (closure_le _).mpr
      intro x hx
      rcases D.split_atom hz hx with hc|ho
      · exact (show D.crossing z ≤ D.crossing z ⊔ D.block s from le_sup_left) hc
      · exact (show D.block s ≤ D.crossing z ⊔ D.block s from le_sup_right)
          (subset_closure ho)
    have J : D.block s ≤ ((dropAt z).comp p).eqLocus p := by
      apply (closure_le _).mpr
      exact fun _ hx => (D.old_atom hz hx).1
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp (H hg)
    have hes : dropAt z (p b) = p b := J hb
    obtain ⟨⟨_,he⟩,hd⟩ := D.crossing_iff.mp ha
    have hv := congrArg (dropAt z) h
    simp only [_root_.map_mul, _root_.map_one, hd, hes, one_mul] at hv
    have := ih hb hv
    subst b
    rw [mul_one] at h ⊢
    rw [he,h,_root_.map_one]

omit [DecidableEq ι] in
theorem conj_one {s : Finset ι} {i : ι} (hi : i ∈ s) (n : ℤ)
    {g : G} (hg : g ∈ D.block s) :
    D.b (of i) ^ n * g * (D.b (of i) ^ n)⁻¹ ∈ D.block s := by
  let t := D.b (of i) ^ n
  let f := MulAut.conj t
  have K : D.block s ≤ (D.block s).comap f.toMonoidHom := by
    refine (closure_le _).mpr ?_
    intro x hx
    change t*x*t⁻¹ ∈ D.block s
    have ha : ⁅t,x⁆ ∈ D.block s := subset_closure (Atom.outer i n hi hx)
    have he : x ∈ D.block s := subset_closure hx
    simpa [commutatorElement_def] using (D.block s).mul_mem ha he
  exact K hg

variable [Fintype ι]
omit [DecidableEq ι] in
instance normal_block : (D.block Finset.univ).Normal := by
  let M := D.block Finset.univ
  have hb : ∀ u : FreeGroup ι, ∀ g ∈ M, D.b u * g * (D.b u)⁻¹ ∈ M := by
    intro u
    induction u using FreeGroup.induction_on with
    | one => simp
    | of i =>
      intro g hg
      simpa using D.conj_one (Finset.mem_univ i) 1 hg
    | inv_of i _ =>
      intro g hg
      simpa using D.conj_one (Finset.mem_univ i) (-1) hg
    | mul x y hx hy =>
      intro g hg
      simpa [mul_assoc] using hx _ (hy _ hg)
  constructor
  intro g hg x
  have eq := D.swapL (D.pb (p x)).symm (D.block_le _ hg)
  rw [commutatorElement_def,commutatorElement_def] at eq
  rw [mul_right_cancel eq]
  exact hb _ _ hg


end Colours
def preCenter (N : Subgroup G) [N.Normal] :=
  (center (G ⧸ N)).comap (QuotientGroup.mk' N)

instance (N : Subgroup G) [N.Normal] : (preCenter N).Normal :=
  by unfold preCenter; infer_instance

theorem mem_preCenter (N : Subgroup G) [N.Normal] (g : G) :
    g ∈ preCenter N ↔ ∀ x : G, ⁅x,g⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  change q g ∈ center (G ⧸ N) ↔ _
  rw [mem_center_iff]
  have h : ∀ x : G, ⁅x,g⁆ ∈ N ↔ q x * q g = q g * q x := by
    intro x
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).symm
  constructor
  · exact fun H x => (h x).mpr (H _)
  · intro H y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    exact (h x).mp (H x)

theorem propagate (N : Subgroup G) [N.Normal] {x : G} {f : FreeGroup ι →* G}
    (h : ∀ i, ⁅f (FreeGroup.of i), x⁆ ∈ N) (t : FreeGroup ι) :
    ⁅f t, x⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have E : ∀ y : G, ⁅y,x⁆ ∈ N ↔ Commute (q y) (q x) := by
    intro y
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).symm
  apply (E _).mpr
  induction t using FreeGroup.induction_on with
  | one => simp
  | of i => exact (E _).mp (h i)
  | inv_of i ih => simpa only [map_inv] using ih.inv_left
  | mul u v hu hv => simpa only [map_mul] using hu.mul_left hv

theorem propagateR (N : Subgroup G) [N.Normal] {x : G} {f : FreeGroup ι →* G}
    (h : ∀ i, ⁅x,f (FreeGroup.of i)⁆ ∈ N) (t : FreeGroup ι) :
    ⁅x,f t⁆ ∈ N := by
  have h' : ∀ i, ⁅f (FreeGroup.of i),x⁆ ∈ N := by
    intro i
    rw [← commutatorElement_inv]
    exact N.inv_mem (h i)
  rw [← commutatorElement_inv]
  exact N.inv_mem (propagate N h' t)

namespace Colours
open FreeGroup
variable {p : G →* FreeGroup ι} {B C : Subgroup G} [B.Normal] [C.Normal]
variable (D : Colours p B C)
set_option linter.unusedSectionVars false

theorem replace3 {x y z : G} (hy : y ∈ B) (hz : z ∈ C) :
    tri x y z = D.mixed (p x) (p y) (p z) := by
  calc
    _ = tri (D.b (p x)) y z :=
      D.swapL (D.pb _).symm (commutator_mem_commutator hy hz)
    _ = tri (D.b (p x)) (D.b (p y)) z :=
      swapR_aux (same_left (D.pb _).symm hz) (D.inB _) D.bAC
    _ = tri (D.c (p x)) (D.b (p y)) z :=
      D.swapL ((D.pb _).trans (D.pc _).symm) (commutator_mem_commutator (D.inB _) hz)
    _ = tri (D.c (p x)) (D.b (p y)) (D.c (p z)) :=
      swapR_aux (same_right (D.pc _).symm (D.inB _)) (D.inC _) D.cAB
    _ = _ := (D.mix_eq _ _ _).symm

variable [Fintype ι]
theorem generate : ⁅(⊤ : Subgroup G), ⁅B,C⁆⁆ ≤ D.block Finset.univ := by
  let N := D.block Finset.univ
  have h : ∀ u v, ⁅D.b u,D.c v⁆ ∈ preCenter N := by
    intro u v
    refine propagate (preCenter N) (fun j => ?_) u
    refine propagateR (preCenter N) (fun k => ?_) v
    apply (mem_preCenter _ _).mpr
    intro t
    rw [D.swapL (D.pb (p t)).symm (commutator_mem_commutator (D.inB _) (D.inC _))]
    exact propagate N (fun i => subset_closure (Atom.basic i j k
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _))) _
  have K : ⁅B,C⁆ ≤ preCenter N := by
    refine commutator_le.mpr (fun x hx y hy => (mem_preCenter N _).mpr ?_)
    intro t
    change tri t x y ∈ N
    rw [D.replace3 hx hy]
    exact (mem_preCenter N _).mp (h _ _) _
  exact commutator_le.mpr (fun x _ y hy => (mem_preCenter N _).mp (K hy) x)

include D in
theorem injective_piece {g : G} (hg : g ∈ ⁅(⊤ : Subgroup G), ⁅B,C⁆⁆) (hp : p g = 1) :
    g = 1 := by
  classical
  exact D.strip _ (D.generate hg) hp

#print axioms injective_piece
end Colours
end Xor4

