module

public import ONModel3D.StatisticalMechanics.LeeYang.Profile
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The sine insertion at one site recovers a two-point reading with
a quadratic error, uniformly in the real action and in the sites. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator

open LeeYang
open LayerBridge.Capacity (mean_const_mul mean_sub abs_mean_le)

private theorem sin_sub {t : ℝ} (ht : |t| ≤ 1) : |Real.sin t - t| ≤ t^2 := by
  have h : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by simpa using ht
  have hx := (Complex.abs_im_le_norm _).trans (Complex.norm_exp_sub_one_sub_id_le h)
  simpa [Complex.exp_im] using hx

variable {I : Type*} {N : ℕ+} {H : (I → Spin N) → ℝ} {t : ℝ}

private theorem bias_le (x : I) (a : Fin N) (σ : I → Spin N) : |bias x a σ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (σ x).val a).trans_eq (norm_eq_of_mem_sphere (σ x))

theorem sine [Fintype I] (hH : Continuous H) (ht : |t| ≤ 1) (x y : I) (a : Fin N) :
    |mean H (fun σ => bias x a σ * Real.sin (t * bias y a σ)) -
      t * mean H (fun σ => bias x a σ * bias y a σ)| ≤ t^2 := by
  have h₁ : Continuous fun σ => bias x a σ * Real.sin (t * bias y a σ) :=
    (continuous_bias x a).mul (Real.continuous_sin.comp ((continuous_bias y a).const_mul t))
  have h₂ := ((continuous_bias x a).fun_mul (continuous_bias y a)).const_mul t
  rw [← mean_const_mul, ← mean_sub H h₁ h₂ hH]
  refine abs_mean_le hH (h₁.fun_sub h₂) fun σ => ?_
  have hb : |t * bias y a σ| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bias_le y a σ)
  have hs := sin_sub (hb.trans ht)
  have he : (t * bias y a σ)^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [mul_left_comm t, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bias_le x a σ)).trans (hs.trans he)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator
