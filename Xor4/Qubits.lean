import Xor4.Size
/-! Polynomial bit and qubit budgets with the improved clock modulus. -/
noncomputable section
namespace Xor4
open Quantum Quantum.ClassTwo Communication Point
open scoped Matrix
open Matrix
variable {E : Type} {Q : Player → Type} {r : ℕ}

/-- An explicit space bound, retaining the state, normalization and matrix projectors. -/
def TensorSmall [NeZero r] (q : (i : Player) → E → Q i) (t : E → ZMod r) (D : ℕ) : Prop :=
  ∃ (I : Player → Type) (_ : ∀ i, Fintype (I i)) (_ : ∀ i, DecidableEq (I i))
    (v : ((i : Player) → I i) → ℂ) (P : (i : Player) → Q i → ZMod r → Matrix (I i) (I i) ℂ),
    (∀ i, Fintype.card (I i) ≤ D) ∧ mass v = 1 ∧ (∀ i x, IsPVM (P i x)) ∧ ∀ e (z : Player → ZMod r), (∑ i, z i) ≠ t e →
      Quantum.tensor (fun i => P i (q i e) (z i)) *ᵥ v = 0

def TalkSmall (q : (i : Player) → E → Q i) (t : E → ZMod r) (b : ℕ) : Prop :=
  ∀ N : ℕ, ∃ T : Talk Q r N b, ∀ x : Fin N → E, T.run q x = ∑ i, t (x i)

theorem TensorSmall.perfect [NeZero r] {q : (i : Player) → E → Q i}
    {t : E → ZMod r} {D : ℕ} (h : TensorSmall q t D) : TensorPerfect q t := by
  obtain ⟨I,fi,de,v,P,_,h⟩ := h
  exact ⟨I,fi,de,v,P,h⟩

theorem TalkSmall.interactive {q : (i : Player) → E → Q i}
    {t : E → ZMod r} {b : ℕ} (h : TalkSmall q t b) : Interactive q t := ⟨b,h⟩

theorem efficient_code (q : (i : Player) → E → Q i) (t : E → ZMod r)
    {M : Type} [Fintype M] (send : (i : Player) → List (Q i) → M)
    (D : ℕ → (Player → M) → ZMod r)
    (hD : ∀ w : List E, D w.length (fun i => send i (w.map (q i))) = (w.map t).sum)
    {b : ℕ} (hb : Fintype.card M ≤ 2^b) :
    TalkSmall q t (4*b) := by
  classical
  have hh : Fintype.card M ≤ Fintype.card (Fin b → Bool) := by simpa using hb
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hh
  let e : (Player × Fin b) ≃ Fin (4*b) :=
    (Fintype.equivFin _).trans (finCongr (by simp [Player]))
  let code := fun a : Player → M => fun j => u (a (e.symm j).1) (e.symm j).2
  have hc : Function.Injective code := by
    intro a b hab
    funext i
    apply u.injective
    funext j
    have hh := congrFun hab (e (i,j))
    unfold code at hh
    simpa using hh
  let _ : Nonempty (Player → M) := ⟨fun i => send i []⟩
  intro N
  let req := fun j => (⟨(e.symm j).1, fun y =>
    u (send (e.symm j).1 (List.ofFn y)) (e.symm j).2⟩ : BitRequest Q N)
  obtain ⟨T,hT⟩ := fixed_queries q req (fun y => D N (Function.invFun code y))
  refine ⟨T, fun x => ?_⟩
  rw [hT]
  let a := fun i => send i (List.ofFn (q i ∘ x))
  change D N (Function.invFun code (code a)) = _
  rw [Function.leftInverse_invFun hc a]
  simpa only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply, a] using
    hD (List.ofFn x)

variable [NeZero r] {n k m : ℕ}
def payload (n k : ℕ) := (k + volume n) * volume n

/-- k is any public upper bound in bits for the alphabet, i.e. r ≤ 2^k. -/
theorem of_small_model (q : (i : Player) → Fin (n+1) → Q i)
    (t : Fin (n+1) → ZMod r) (hk : r ≤ 2^k)
    (hm : 0 < m) (hm' : m ≤ r * 2 ^ volume n) (h : Model q t m) :
    TensorSmall q t (2^(k + payload n k)) ∧ TalkSmall q t (4 * payload n k) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let G := Cell n (ZMod m)
  let L : (i : Player) → Q i → G := fun i x => Cell.reduce n m (alphabet q i x)
  have size : Fintype.card G ≤ 2 ^ payload n k := by
    change Fintype.card (Cell n (ZMod m)) ≤ _
    rw [Cell.card,payload,pow_mul,show n + n.choose 2 = volume n by
      rw [volume,Nat.choose_succ_succ n 1,Nat.choose_one_right]]
    apply Nat.pow_le_pow_left
    rw [pow_add]
    exact hm'.trans (Nat.mul_le_mul_right _ hk)
  obtain ⟨H,χ,hg,hχ⟩ := h
  have hh : ∀ e, (fun i => L i (q i e)) ∈ H := hg
  have he : ∀ e, χ ⟨fun i => L i (q i e), hh e⟩ = ZMod.toCircle (t e - t (Fin.last n)) := hχ
  constructor
  · obtain ⟨v,P,hv,hP,hz⟩ := projective_strategy (G := fun _ => G) q L t (Fin.last n) χ hh he
    refine ⟨fun _ => ZMod r × G,fun _ => inferInstance,fun _ => inferInstance,
      v,P, fun _ => ?_,hv,hP,hz⟩
    rw [Fintype.card_prod,ZMod.card,pow_add]
    exact Nat.mul_le_mul hk size
  · obtain ⟨D,hD⟩ := exact_protocol (G := fun _ => G) q L t (Fin.last n) χ hh he
    exact efficient_code q t (sendProduct (G := fun _ => G) L) D hD size

theorem polynomial_resources (q : (i : Player) → Fin (n+1) → Q i)
    (t : Fin (n+1) → ZMod r) (hk : r ≤ 2^k) (ht : Valid q t) :
    TensorSmall q t (2^(k + payload n k)) ∧ TalkSmall q t (4 * payload n k) := by
  obtain ⟨m,hm,hm',h⟩ := small_model q t ht
  exact of_small_model q t hk hm hm' h

theorem resource_equivalence [∀ i, Fintype (Q i)] (q : (i : Player) → Fin (n+1) → Q i)
    (t : Fin (n+1) → ZMod r) (p : Fin (n+1) → ℝ)
    (hp : ∀ e, 0 < p e) (ht : ∑ e, p e = 1) (hk : r ≤ 2^k) :
    (commutingValue q t p = 1 ↔ TensorSmall q t (2^(k + payload n k))) ∧
    (commutingValue q t p = 1 ↔ TalkSmall q t (4 * payload n k)) := by
  have f := finite_dimension q t p hp ht
  have e := f.trans (perfect_iff_valid q t)
  exact ⟨⟨fun h => (polynomial_resources q t hk (e.mp h)).1,
            fun h => f.mpr h.perfect⟩,
         ⟨fun h => (polynomial_resources q t hk (e.mp h)).2,
            fun h => e.mpr ((interactive_valid q t).mp h.interactive)⟩⟩

#print axioms polynomial_resources
#print axioms resource_equivalence
end Xor4
