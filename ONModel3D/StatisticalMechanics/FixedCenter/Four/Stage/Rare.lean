module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Initial

/-! A one-row posterior lower-tail estimate controls the entrance
frequency of the second visit, even with the full random tape. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise Finset LeeYang
open scoped Classical

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}

def Rare (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (p L D : ℝ) : Prop :=
  ∀ (i : T) (F : (T → Bool) → (Vertex T → Spin N) → Finset (Vertex T)), Reads a b F →
    (∀ w τ, .inr i ∉ F w τ) →
    (∑ w, coin p w * mean H (fun τ =>
      if look hab H (fun η => (η (.inr i)).val a ^ 2 - (η (.inr i)).val b ^ 2)
        (F w τ) τ < L then 1 else 0)) ≤ D

variable {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T (R+1)} {j : Fin (R+1)}

theorem after_test (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ)
    (hs : 0 + 1 = j.val) (test : P.byTwo 0 = true)
    (x : T) (ω : Tape T (R+1)) (σ : Vertex T → Spin N) :
    entrance hab H P j x ω σ =
      if look hab H (fun η => (η (.inr x)).val a ^ 2 - (η (.inr x)).val b ^ 2)
        (record hab H P x (ω 0) σ) σ < P.lower 0 then 1 else 0 := by
  simp only [entrance, enter_next hab H P 0 j hs, accept_A hab H test,
    enter_zero hab H P, true_and, not_le, A, record_eq hab H P x ω σ]

theorem Rare.visit [Nonempty T] {D : ℝ} (hH : Continuous H)
    (hs : 0 + 1 = j.val) (test : P.byTwo 0 = true)
    (h : Rare hab H (P.p 0) (P.lower 0) D) :
    avg H P (entrance hab H P j) ≤ D := by
  have hf (x : T) : (∑ ω : Tape T (R+1), pathMass P.p ω * mean H (entrance hab H P j x ω)) ≤ D := by
    have he := h x (record hab H P x) (record_reads hab H P hH x) (record_unread hab H P x)
    let f := fun w : T → Bool => mean H (fun τ =>
      if look hab H (fun η => (η (.inr x)).val a ^ 2 - (η (.inr x)).val b ^ 2)
        (record hab H P x w τ) τ < P.lower 0 then 1 else 0)
    have hx (ω : Tape T (R+1)) : mean H (entrance hab H P j x ω) = f (ω 0) :=
      congrArg (mean H) (funext (after_test hab H hs test x ω))
    simp only [hx, path_first P f]
    exact he
  unfold avg
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ => hf x))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (Fintype.card T:ℝ) ≠ 0)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
