module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Rate.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fit stationary intersection estimates, including their additive errors, to the same prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Rates

variable {b g a J c κ H K C d f o U : ℝ} {n : ℕ} {z : Site}

theorem stationary_ring (h : Rates b g a J c κ H K C d n) (hf : 0 ≤ f)
    (ho : o ≤ d^(1/5:ℝ)) (hU : d^a ≤ U) :
    2*f*o + d^J ≤ C*d^(1/10:ℝ)*f + C*d^(20*g)*U^2 := by
  have hd := h.pos
  refine add_le_add ?_ ((h.additive hU (show 20*g ≤ 5 by linarith only [h.low])).trans ?_)
  · rw [mul_right_comm]
    have h₀ := ho.trans (h.weaker (by norm_num : (1/10:ℝ) ≤ 1/5))
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₀ zero_le_two).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.base]) (by positivity))) hf
  · rw [mul_assoc C]
    exact le_mul_of_one_le_left (by positivity) h.one

theorem stationary_alarm (h : Rates b g a J c κ H K C d n) (hf : 0 ≤ f)
    (ho : o ≤ d^(1/3:ℝ)) (hU : d^a ≤ U) (hz : z ∈ box n) :
    2*o*((κ⁻¹)^27*f) + d^J ≤ C*d^(1/5:ℝ)*f + C*d^(20*g)*Wall.decay b z*U^2 := by
  have hd := h.pos
  have hk := h.floor
  refine add_le_add ?_ ((h.tilted hU hz).trans ?_)
  · have h₀ := ho.trans (h.weaker (by norm_num : (1/5:ℝ) ≤ 1/3))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.rows
      (Real.rpow_nonneg hd.le _)) hf)
    rw [mul_mul_mul_comm,mul_assoc (2*(κ⁻¹)^27)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ hf) (by positivity)
  · have hdecay := Wall.decay_nonneg b z
    rw [mul_assoc C,mul_assoc C]
    exact le_mul_of_one_le_left (by positivity) h.one

theorem stationary_fault (h : Rates b g a J c κ H K C d n) (hU : d^a ≤ U) :
    4*(U^2*d^(3/8:ℝ)) + 3*d^J ≤ C*d^(1/6:ℝ)*U^2 := by
  have h₁ := h.additive hU (by norm_num : (1/6:ℝ) ≤ 5)
  have h₂ := mul_le_mul_of_nonneg_right (h.weaker (by norm_num : (1/6:ℝ) ≤ 3/8)) (sq_nonneg U)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.base
    (Real.rpow_nonneg h.pos.le (1/6))) (sq_nonneg U)
  linarith only [h₁,h₂,h₃]

end Rates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
