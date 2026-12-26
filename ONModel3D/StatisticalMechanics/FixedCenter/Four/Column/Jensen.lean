module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition
import Mathlib.Tactic.FieldSimp

/-! An endpoint weighting by a function between zero and one costs at
most the logarithm of its reciprocal expectation. We use the tangent
inequality for the exponential at the weighted mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Real
open LayerBridge.Capacity (mean_const_mul mean_add mean_mono)

variable {I : Type} [Fintype I] {N : ℕ+} {H F X : (I → Spin N) → ℝ}

private theorem tangent {w : ℝ} (h : w ∈ Set.Icc (0:ℝ) 1) (t z x : ℝ) :
    exp (t*z) * ((1-t*z)*w + t*(w*x)) ≤ exp (t*x) := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (t*x-t*z)) h.1
  calc
    _ = exp (t*z) * (w * (t*x-t*z+1)) := by ring
    _ ≤ exp (t*z) * exp (t*x-t*z) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_of_le_one_left (exp_pos _).le h.2)) (exp_pos _).le
    _ = exp (t*x) := by rw [← exp_add, add_sub_cancel]

theorem weighted_jensen (hH : Continuous H) (hF : Continuous F) (hX : Continuous X)
    (hf : ∀ σ, F σ ∈ Set.Icc (0:ℝ) 1) (hm : 0 < mean H F) (t : ℝ) :
    exp (t * (mean H (fun σ => F σ * X σ) / mean H F)) * mean H F ≤
      mean H (fun σ => exp (t*X σ)) := by
  let z := mean H (fun σ => F σ * X σ) / mean H F
  have hc : Continuous fun σ => F σ * X σ := hF.mul hX
  have h₁ := hF.const_mul (1-t*z)
  have h₂ := hc.const_mul t
  have hu := mean_mono hH ((h₁.fun_add h₂).const_mul (exp (t*z))) (hX.const_mul t).rexp
    (fun σ => tangent (hf σ) t z (X σ))
  rw [mean_const_mul, mean_add _ h₁ h₂ hH, mean_const_mul, mean_const_mul] at hu
  have he : (1-t*z)*mean H F + t*mean H (fun σ => F σ * X σ) = mean H F := by
    unfold z
    field_simp
    ring
  rwa [he] at hu

theorem weighted_lower (hH : Continuous H) (hF : Continuous F) (hX : Continuous X)
    (hf : ∀ σ, F σ ∈ Set.Icc (0:ℝ) 1) (hm : 0 < mean H F) {R : ℝ} (hR : 0 < R)
    (he : mean H (fun σ => exp (-(1/(4*R))*X σ)) ≤ exp (-(1/(4*R))*mean H X + 1)) :
    mean H F * (mean H X - 4*(1+log (1/mean H F))*R) ≤ mean H (fun σ => F σ * X σ) := by
  have hh := (weighted_jensen hH hF hX hf hm (-(1/(4*R)))).trans he
  have hl := (log_le_iff_le_exp (mul_pos (exp_pos _) hm)).mpr hh
  rw [log_mul (exp_pos _).ne' hm.ne', log_exp] at hl
  rw [one_div, log_inv]
  field_simp at hl
  linarith only [hl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
