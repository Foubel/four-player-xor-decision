import Xor4.Hadamard
import Xor4.Area

/-! Four ones (or signed ones) per incidence or commutator column. -/
noncomputable section
namespace Xor4.Quantum.ClassTwo
open scoped commutatorElement

variable {d : Fin 4 → ℕ} {n : ℕ}

def IsPoint {k : ℕ} (x : Cell k ℤ) := x = 1 ∨ ∃ i, x = Xor4.letter i

theorem IsPoint.simple {k : ℕ} {x : Cell k ℤ} (h : IsPoint x) : Cell.Simple x := by
  rcases h with rfl|⟨j,rfl⟩
  · exact Cell.simple_one
  · exact Cell.simple_letter j

theorem basic_norm {k : ℕ} {x : Cell k ℤ} (h : IsPoint x) : ∑ i, (x.a i)^2 ≤ 1 := by
  rcases h with rfl|⟨j,rfl⟩
  · simp
  · simp [letter,ite_pow]

lemma single_wedge {k : ℕ} (a b : Fin k) (p : Pair k)
    (h : (a,b) ≠ p.val) (h' : (b,a) ≠ p.val) :
    (⁅letter a,letter b⁆).c p = 0 := by
  rw [cell_bracket]
  simp only [letter]
  split_ifs <;> norm_num <;> grind

theorem basic_wedge {k : ℕ} {x y : Cell k ℤ} (hx : IsPoint x) (hy : IsPoint y) :
    ∑ p, ((⁅x,y⁆).c p)^2 ≤ 1 := by
  rcases hx with rfl|⟨a,rfl⟩
  · simp
  rcases hy with rfl|⟨b,rfl⟩
  · simp
  have hu (p : Pair k) : ((⁅letter a,letter b⁆).c p)^2 ≤ 1 := by
    rw [cell_bracket]
    simp only [letter]
    split_ifs <;> norm_num
  rcases lt_trichotomy a b with hl|rfl|hl
  · let z : Pair k := ⟨(a,b),hl⟩
    rw [Fintype.sum_eq_single z]
    · exact hu z
    · intro p hp
      rw [single_wedge,zero_pow (by decide : (2:ℕ) ≠ 0)]
      · exact fun h => hp (Subtype.ext h.symm)
      · intro h
        have h' := p.property
        rw [← h] at h'
        exact (lt_asymm hl h')
  · simp
  · let z : Pair k := ⟨(b,a),hl⟩
    rw [Fintype.sum_eq_single z]
    · exact hu z
    · intro p hp
      rw [single_wedge,zero_pow (by decide : (2:ℕ) ≠ 0)]
      · intro h
        have h' := p.property
        rw [← h] at h'
        exact (lt_asymm hl h')
      · exact fun h => hp (Subtype.ext h.symm)

def upperColumns (g : Fin n → Columns d ℤ) (p : Pair n) :=
  second ⁅g p.val.1,g p.val.2⁆

lemma commutator_eq_upper (g : Fin n → Columns d ℤ) :
    commutatorImage g = AddSubgroup.closure (Set.range (upperColumns g)) := by
  rw [Xor4.Algorithm.commutatorImage_eq_range]
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    change (∑ p : Pair n, z p • upperColumns g p) ∈ _
    refine AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _ ?_ _)
    exact AddSubgroup.subset_closure (Set.mem_range_self _)
  · apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨p,rfl⟩
    exact ⟨_,Xor4.Algorithm.correctionSum_unit g p⟩

lemma first_eq_columns (g : Fin n → Columns d ℤ) :
    firstImage (FreeGroup.lift g).range = AddSubgroup.closure (Set.range (first ∘ g)) := by
  apply le_antisymm
  · rintro _ ⟨⟨_,w,rfl⟩,rfl⟩
    change first (FreeGroup.lift g w) ∈ _
    rw [← Xor4.Algorithm.linear_counts]
    refine AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _ ?_ _)
    exact AddSubgroup.subset_closure ⟨j,rfl⟩
  · apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨e,rfl⟩
    exact ⟨⟨g e,FreeGroup.of e,FreeGroup.lift_apply_of⟩,rfl⟩

def flat {I : Type} (P : I → Type) : ((i : I) → P i → ℤ) →+ (Sigma P → ℤ) where
  toFun x p := x p.fst p.snd
  map_zero' := rfl
  map_add' _ _ := rfl

theorem flat_clears {I J : Type} {P : I → Type} (v : J → (i : I) → P i → ℤ) {s : ℕ}
    (h : Clears (AddSubgroup.closure (Set.range (flat P ∘ v))) s) :
    Clears (AddSubgroup.closure (Set.range v)) s := by
  rw [Set.range_comp, ← AddMonoidHom.map_closure] at h
  intro k hk x hx
  obtain ⟨y,hy,he⟩ := h k hk (flat P x) ⟨k • x,hx,map_nsmul _ _ _⟩
  rw [← map_nsmul] at he
  have eq : y = s • x := funext fun i => funext fun j => congrFun he ⟨i,j⟩
  exact eq ▸ hy


lemma norm_four {P : Fin 4 → Type} [∀ i, Fintype (P i)] (x : (i : Fin 4) → P i → ℤ)
    (hx : ∀ i, ∑ j, (x i j)^2 ≤ 1) : ∑ j, (flat P x j)^2 ≤ 4 := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _i : Fin 4, (1:ℤ) := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp

lemma norm_first (g : Fin n → Columns d ℤ) (hg : ∀ e i, IsPoint (g e i)) (e : Fin n) :
    ∑ j, ((flat (fun i => Fin (d i)) ∘ (first ∘ g)) e j)^2 ≤ 4 :=
  norm_four (first (g e)) fun i => basic_norm (hg e i)

lemma norm_second (g : Fin n → Columns d ℤ) (hg : ∀ e i, IsPoint (g e i)) (p : Pair n) :
    ∑ j, ((flat (fun i => Pair (d i)) ∘ upperColumns g) p j)^2 ≤ 4 :=
  norm_four (upperColumns g p) fun i => basic_wedge (hg p.val.1 i) (hg p.val.2 i)

lemma pair_card (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  change Fintype.card {x : Fin n × Fin n // x.1 < x.2} = n.choose 2
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem sparse_bounds (g : Fin n → Columns d ℤ) (hg : ∀ e i, IsPoint (g e i)) :
    ∃ s u : ℕ, 0 < s ∧ 0 < u ∧ s * u ≤ 2 ^ ((n+1).choose 2) ∧
      Clears (firstImage (FreeGroup.lift g).range) s ∧
      Clears (centralImage (FreeGroup.lift g).range) u := by
  obtain ⟨s,hs,hb,hs'⟩ := sparse_clear _ (norm_first g hg)
  obtain ⟨u,hu,hu',hc⟩ := sparse_clear _ (norm_second g hg)
  refine ⟨s,u,hs,hu,?_,?_,?_⟩
  · rw [Fintype.card_fin] at hb
    rw [pair_card] at hu'
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add]
    exact Nat.mul_le_mul hb hu'
  · rw [first_eq_columns]
    exact flat_clears _ hs'
  · apply clears_central_of_commutators g (fun e i => (hg e i).simple)
    rw [commutator_eq_upper]
    exact flat_clears _ hc

#print axioms sparse_bounds
end Xor4.Quantum.ClassTwo
