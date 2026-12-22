import Xor4.Quantum

namespace Xor4.Communication
open Xor4.Quantum

/-- Une projection des lettres conserve les signes. -/
def projectWord {E A : Type} (q : E → A) (w : List (E × Bool)) : List (A × Bool) :=
  w.map fun a => (q a.1, a.2)

/-- Condition combinatoire du recollement. Le rang est un entier
strictement positif, par exemple un codage lexicographique du profil
de pile. La seconde lecture du mot de couples est librement triviale
sur les colonnes elles-mêmes. -/
structure Descent where
  rank : {E A : Type} → (E → A) → List (E × Bool) → ℕ
  pos : ∀ {E A : Type} (q : E → A) (w : List (E × Bool)), 0 < rank q w
  step : ∀ {E I : Type} {A : I → Type} [Fintype I] [Nonempty I]
    (q : (i : I) → E → A i) (w : List (E × Bool)) (m : ℕ),
    (∀ i, evaluate (fun e => FreeGroup.of (q i e)) w = 1) →
    (∀ i, rank (q i) w ≤ m) → (∃ i, rank (q i) w = m) →
    ∃ v : List ((E × E) × Bool),
      projectWord Prod.fst v = w ∧
      evaluate FreeGroup.of (projectWord Prod.snd v) = 1 ∧
      (∀ a ∈ v, a.1.2 ∈ w.map Prod.fst ∧
        ∀ i, rank (q i) w = m → q i a.1.1 = q i a.1.2) ∧
      ∀ i, rank (q i) w < m →
        rank (fun x : E × E => q i x.1) v < m ∧
        rank (fun x : E × E => q i x.2) v < m

end Xor4.Communication
