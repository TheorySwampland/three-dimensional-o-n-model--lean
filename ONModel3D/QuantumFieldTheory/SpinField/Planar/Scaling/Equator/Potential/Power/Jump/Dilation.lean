module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Primitive
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! The lower half of a nonnegative power average can cost at most
three halves of the full average, uniformly up to exponent one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power.Jump

variable {p : ℝ}

/-- Half-aperture dilation for the positive endpoint excess. -/
theorem dilation (hp : 0 < p) (hp' : p ≤ 1/2) (s : ℝ) (D : ℝ → ℝ)
    (hn : ∀ a ∈ Ioc 0 (Real.exp s), 0 ≤ D a)
    (hi : Integrable (fun r => D (Real.exp s * r)) (law p)) :
    read p D (s - Real.log 2) ≤ 3/2 * read p D s := by
  have hls : s - Real.log 2 ≤ s := sub_le_self _ (Real.log_nonneg one_le_two)
  have hn' : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (Real.exp s)), 0 ≤ weighted p D r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hr.1.le _)) (hn _ hr)
  have hh := intervalIntegral.integral_mono_interval le_rfl
    (Real.exp_pos (s - Real.log 2)).le (Real.exp_le_exp.mpr hls) hn'
    (weighted_integrable hp D s hi)
  rw [primitive hp, primitive hp] at hh
  have he : read p D (s - Real.log 2) ≤ (2 : ℝ) ^ p * read p D s := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (p * (s - Real.log 2)))
    rw [← mul_assoc, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add,
      show p * (s - Real.log 2) + Real.log 2 * p = p * s by ring]
    exact hh
  have hd : 0 ≤ read p D s := by
    apply integral_nonneg_of_ae
    filter_upwards [support p] with r hr
    exact hn _ ⟨mul_pos (Real.exp_pos _) hr.1, mul_le_of_le_one_right (Real.exp_pos _).le hr.2⟩
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hd)
  have h₁ := Real.rpow_le_rpow_of_exponent_le one_le_two hp'
  rw [← Real.sqrt_eq_rpow] at h₁
  exact h₁.trans Real.sqrt_two_lt_three_halves.le

end Power.Jump

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
