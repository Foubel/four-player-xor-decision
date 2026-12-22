import Xor4.Contraction
/-! Integral lifting of ordered relations for four arbitrary finite alphabets. -/
namespace Xor4
open Subgroup
open scoped commutatorElement

variable {ι : Type} {A B C D : Subgroup (FreeGroup ι)}
variable [A.Normal] [B.Normal] [C.Normal] [D.Normal]

def Candidates (A B C D : Subgroup (FreeGroup ι)) (w : FreeGroup ι) :=
  ∃ M : Subgroup (FreeGroup ι), M.Normal ∧ Ident M ∧ w ∈ M ⊔ lower3 (FreeGroup ι) ∧
  ∃ i j : Option ι, vertex i ∉ M ∧ edge i j ∉ M ∧ edge i j ∉ A ⊓ B ⊓ C ⊓ D ∧
   (A ≤ M ∨ edge i j ∈ A) ∧ (B ≤ M ∨ edge i j ∈ B) ∧
   (C ≤ M ∨ edge i j ∈ C) ∧ (D ≤ M ∨ edge i j ∈ D)

theorem reduce_or_contract (ha : Ident A) (hb : Ident B) (hc : Ident C) (hd : Ident D)
    {w : FreeGroup ι} (a : w ∈ A ⊔ lower3 (FreeGroup ι)) (b : w ∈ B ⊔ lower3 (FreeGroup ι)) :
    ((A ⊔ B ⊔ C = ⊤) ∧ (A ⊔ B ⊔ D = ⊤) ∧ (A ⊔ C ⊔ D = ⊤) ∧ (B ⊔ C ⊔ D = ⊤)) ∨
    Candidates A B C D w := by
  have x : ∀ (X Y Z : Subgroup (FreeGroup ι)), X ≤ X ⊔ Y ⊔ Z :=
    fun _ _ _ => le_trans le_sup_left le_sup_left
  have y : ∀ (X Y Z : Subgroup (FreeGroup ι)), Y ≤ X ⊔ Y ⊔ Z :=
    fun _ _ _ => le_trans le_sup_right le_sup_left
  have wh {X Y Z : Subgroup (FreeGroup ι)} (h : w ∈ X ⊔ lower3 (FreeGroup ι)) :
      w ∈ (X ⊔ Y ⊔ Z) ⊔ lower3 (FreeGroup ι) :=
    (sup_le_sup (x X Y Z) (le_refl (lower3 (FreeGroup ι)))) h
  by_cases abc : A ⊔ B ⊔ C = ⊤
  · by_cases abd : A ⊔ B ⊔ D = ⊤
    · by_cases acd : A ⊔ C ⊔ D = ⊤
      · by_cases bcd : B ⊔ C ⊔ D = ⊤
        · exact Or.inl ⟨abc,abd,acd,bcd⟩
        obtain ⟨i,j,hi,hij,e⟩ := separating bcd ha
        exact Or.inr ⟨B ⊔ C ⊔ D,inferInstance,(hb.join hc).join hd,wh b,i,j,hi,hij,
          fun h => hij (x B C D h.1.1.2),e,Or.inl (x B C D),Or.inl (y B C D),Or.inl le_sup_right⟩
      obtain ⟨i,j,hi,hij,e⟩ := separating acd hb
      exact Or.inr ⟨A ⊔ C ⊔ D,inferInstance,(ha.join hc).join hd,wh a,i,j,hi,hij,
        fun h => hij (x A C D h.1.1.1),Or.inl (x A C D),e,Or.inl (y A C D),Or.inl le_sup_right⟩
    obtain ⟨i,j,hi,hij,e⟩ := separating abd hc
    exact Or.inr ⟨A ⊔ B ⊔ D,inferInstance,(ha.join hb).join hd,wh a,i,j,hi,hij,
      fun h => hij (x A B D h.1.1.1),Or.inl (x A B D),Or.inl (y A B D),e,Or.inl le_sup_right⟩
  obtain ⟨i,j,hi,hij,e⟩ := separating abc hd
  exact Or.inr ⟨A ⊔ B ⊔ C,inferInstance,(ha.join hb).join hc,wh a,i,j,hi,hij,
    fun h => hij (x A B C h.1.1.1),Or.inl (x A B C),Or.inl (y A B C),Or.inl le_sup_right,e⟩

open scoped Classical in
noncomputable def missing [Fintype ι] (A : Subgroup (FreeGroup ι)) :=
  Finset.univ.filter (fun ij : Option ι × Option ι => edge ij.1 ij.2 ∉ A)

omit [A.Normal] [B.Normal] in
theorem fewer [Fintype ι] (h : A ≤ B) {i j : Option ι} (e : edge i j ∉ A)
    (f : edge i j ∈ B) : (missing B).card < (missing A).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro p hp
    simp [missing] at hp ⊢
    exact fun hx => hp (h hx)
  · intro t
    have hm : (i,j) ∈ missing A := by simpa [missing] using e
    have u := t hm
    simp [missing,f] at u

variable {V : Type} [CommGroup V]

theorem lift_loop [Fintype ι] (f : FreeGroup ι →* V) (w : FreeGroup ι) (n : ℕ)
    (ha : Ident A) (hb : Ident B) (hc : Ident C) (hd : Ident D)
    (a : w ∈ A ⊔ lower3 (FreeGroup ι)) (b : w ∈ B ⊔ lower3 (FreeGroup ι))
    (c : w ∈ C ⊔ lower3 (FreeGroup ι)) (d : w ∈ D ⊔ lower3 (FreeGroup ι))
    (hn : (missing (A ⊓ B ⊓ C ⊓ D)).card = n) :
    ∃ z ∈ A ⊓ B ⊓ C ⊓ D, f z = f w := by
  induction n using Nat.strong_induction_on generalizing A B C D f with
  | h n ih =>
    rcases reduce_or_contract ha hb hc hd a b with ⟨abc,abd,acd,bcd⟩|⟨M,_,hm,hwm,i,j,hi,hij,hf,e₁,e₂,e₃,e₄⟩
    · have h := lift_reduced (ha.join hb).free (ha.join hc).free (hb.join hc).free
        (ha.join hd).free (hb.join hd).free (hc.join hd).free abc abd acd bcd a b c d
      obtain ⟨z,hz,y,hy,rfl⟩ := mem_sup_of_normal_right.mp h
      exact ⟨z,hz,by rw [map_mul,MonoidHom.mem_ker.mp (kills_three f hy),mul_one]⟩
    · obtain ⟨s,hs,eq,_,_⟩ := contraction hm hi hij
      let L := normalClosure {edge i j}
      have sl := Ident.single i j
      have m (X : Subgroup (FreeGroup ι)) : X ≤ X ⊔ L := le_sup_left
      have up (X : Subgroup (FreeGroup ι)) (h : w ∈ X ⊔ lower3 (FreeGroup ι)) :
          w ∈ (X ⊔ L) ⊔ lower3 (FreeGroup ι) :=
        (sup_le_sup (m X) (le_refl (lower3 (FreeGroup ι)))) h
      have hL (X : Subgroup (FreeGroup ι)) : edge i j ∈ X ⊔ L :=
        (le_sup_right : L ≤ X ⊔ L) (subset_normalClosure (Set.mem_singleton _))
      have drop := fewer (inf_le_inf (inf_le_inf (inf_le_inf (m A) (m B)) (m C)) (m D)) hf
        ⟨⟨⟨hL A,hL B⟩,hL C⟩,hL D⟩
      rw [hn] at drop
      obtain ⟨z,hz,ez⟩ := ih _ drop (f.comp s) (ha.join sl) (hb.join sl) (hc.join sl) (hd.join sl)
        (up A a) (up B b) (up C c) (up D d) rfl
      refine ⟨s z,⟨⟨⟨hs A ha e₁ hz.1.1.1,hs B hb e₂ hz.1.1.2⟩,hs C hc e₃ hz.1.2⟩,
        hs D hd e₄ hz.2⟩,?_⟩
      exact ez.trans (eq V f w hwm)

#print axioms lift_loop
end Xor4
