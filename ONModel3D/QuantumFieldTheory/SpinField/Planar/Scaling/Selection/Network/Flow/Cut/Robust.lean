module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Stability of a finite renewal at a strictly contracting reference step. The perturbed ambient space need not be identified with the reference space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

namespace Feedback

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (a : Feedback E X) {q : ℝ}

private theorem parameters (ha : ‖a.full‖ < q) :
    ∃ P M : ℝ, 0 < P ∧ 0 < M ∧
      ‖a.full‖ * P + 2 * ‖a.U‖ ≤ P*q ∧ ‖a.V‖ * P + 2 ≤ M := by
  let P := (2*‖a.U‖ + 1) / (q - ‖a.full‖)
  have hp : 0 < P := div_pos (by positivity) (sub_pos.mpr ha)
  have he : P * (q - ‖a.full‖) = 2*‖a.U‖ + 1 := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  exact ⟨P,‖a.V‖*P+2,hp,by positivity,by linarith only [he],le_rfl⟩

private theorem driven {H : ℕ → X →L[ℝ] X} {b w : ℕ → X} {C M : ℝ}
    (hq : 0 < q) (hc : 0 ≤ C) (hm : 0 < M)
    (he : ∀ n, w n = b n + past H w n) (n : ℕ)
    (hk : cost q (H-a.kernel) n ≤ M⁻¹) (hb : ‖b n‖ ≤ C*q^n)
    (hw : ∀ i < n, ‖w i‖ ≤ M*C*q^i) :
    ∃ y, ‖y‖ ≤ 2*C*q^n ∧ w n = a.V (a.state w n) + y := by
  refine ⟨b n + past (H-a.kernel) w n,?_,?_⟩
  · have hd := (past_bound hq hw).trans (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [mul_assoc,inv_mul_cancel_left₀ hm.ne'] at hd
    exact (norm_add_le _ _).trans ((add_le_add hb hd).trans_eq (by ring))
  rw [past_sub,a.kernel_past,he]
  abel

theorem robust (hq : 0 < q) (ha : ‖a.full‖ < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : ℕ → X →L[ℝ] X, (∀ n, cost q (H-a.kernel) n ≤ δ) →
      ∀ b w : ℕ → X, Decay q b → (∀ n, w n = b n + past H w n) → Decay q w := by
  obtain ⟨P,M,hp,hm,h₁,h₂⟩ := a.parameters ha
  refine ⟨M⁻¹,inv_pos.mpr hm,fun H hk b w hb he => ?_⟩
  obtain ⟨C,hc,hb⟩ := hb
  have hi (n : ℕ) : ‖a.state w n‖ ≤ P*C*q^n ∧ ∀ i < n, ‖w i‖ ≤ M*C*q^i := by
    induction n with
    | zero =>
      rw [a.state_zero,norm_zero]
      exact ⟨by positivity,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      obtain ⟨y,hy,hw⟩ := a.driven hq hc hm he n (hk n) (hb n) ih.2
      constructor
      · rw [a.state_step w n hw]
        refine (norm_add_le _ _).trans ((add_le_add (a.full.le_opNorm_of_le ih.1)
          (a.U.le_opNorm_of_le hy)).trans ?_)
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C*q^n)]
      intro i h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | hi
      · exact ih.2 _ h'
      subst i
      rw [hw]
      refine (norm_add_le _ _).trans ((add_le_add (a.V.le_opNorm_of_le ih.1) hy).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ C*q^n)]
  exact ⟨M*C,by positivity,fun n => (hi (n+1)).2 _ (Nat.lt_succ_self n)⟩

end Feedback

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
