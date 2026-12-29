module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! A symmetric chain with a geometric norm bound controls its
first step. The prefactor may depend on the initial vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : ℕ → E} {R D : ℝ}

theorem first_bound (hR : 0 < R)
    (hs : ∀ n, ⟪x (n+1),x (n+1)⟫_ℂ = ⟪x n,x (n+2)⟫_ℂ)
    (hb : ∀ n, ‖x n‖ ≤ D * R^n) :
    ‖x 1‖ ≤ R * ‖x 0‖ := by
  have he (n : ℕ) : ‖x (n+1)‖ ^ 2 ≤ ‖x n‖ * ‖x (n+2)‖ := by
    have hi := norm_inner_le_norm (𝕜 := ℂ) (x n) (x (n+2))
    rwa [← hs n,← inner_self_re_eq_norm,inner_self_eq_norm_sq] at hi
  by_contra! h
  have hp : 0 < ‖x 0‖ := by
    by_contra! h₀
    have hz := le_antisymm h₀ (norm_nonneg _)
    rw [hz,mul_zero] at h
    have hu := he 0
    rw [hz,zero_mul] at hu
    exact (sq_pos_of_pos h).not_ge hu
  let r := ‖x 1‖ / ‖x 0‖
  have hr : R < r := (lt_div_iff₀ hp).mpr h
  have hr' := hR.trans hr
  have hstep (n : ℕ) : 0 < ‖x n‖ ∧ r * ‖x n‖ ≤ ‖x (n+1)‖ := by
    induction n with
    | zero => exact ⟨hp,(div_mul_cancel₀ _ hp.ne').le⟩
    | succ n ih =>
      have hn := (mul_pos hr' ih.1).trans_le ih.2
      refine ⟨hn,(mul_le_mul_iff_right₀ ih.1).mp ?_⟩
      rw [← mul_assoc,mul_comm _ r]
      exact (mul_le_mul_of_nonneg_right ih.2 hn.le).trans (by rw [← sq]; exact he n)
  have hl (n : ℕ) : r^n * ‖x 0‖ ≤ ‖x n‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hr'.le).trans (hstep n).2
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hR).mpr hr)).eventually_gt_atTop (D / ‖x 0‖)).exists
  rw [div_pow,div_lt_div_iff₀ hp (pow_pos hR _)] at hn
  exact hn.not_ge ((hl n).trans (hb n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
