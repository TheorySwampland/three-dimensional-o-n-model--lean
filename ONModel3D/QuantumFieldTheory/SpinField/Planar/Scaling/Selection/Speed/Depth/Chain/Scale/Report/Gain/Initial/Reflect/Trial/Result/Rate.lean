module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Setting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the trial clipping threshold to be the inverse of
a small exponential. Cubic volume growth then leaves a polynomial
of degree five after converting mean excess to a tail estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics Carrier
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Real (exp)
open scoped Classical

variable {K C c : ℝ}

/-- Common per-site allowance for the three approximation estimates. -/
def siteRate (C c : ℝ) (ℓ : ℕ) : ℝ := C * exp (-(3*c*ℓ))

theorem siteRate_fourth (hK : K ≤ C) (c : ℝ) (ℓ : ℕ) :
    K ≤ siteRate C c ℓ * exp (c*ℓ)^3 := by
  rw [siteRate,mul_assoc,← Real.exp_natCast_mul,← Real.exp_add]
  push_cast
  rw [show -(3*c*ℓ) + 3*(c*ℓ) = 0 by ring,Real.exp_zero,mul_one]
  exact hK

theorem countBox_bound (R : ℕ) : countBox R ≤ 8 * (1+(R:ℝ))^3 := by
  rw [countBox,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  have he : 2*(R:ℝ)+1 ≤ 2*(1+(R:ℝ)) := by linarith
  exact (pow_le_pow_left₀ (by positivity) he 3).trans_eq (by ring)

theorem trial_rate (hC : 1 ≤ C) (c : ℝ) (ℓ R : ℕ) :
    24 * sumBound R (exp (c*ℓ)) * (countBox R * costBound R (siteRate C c ℓ)) ≤
      (512*C*(1+(R:ℝ))^5*exp (-(c*ℓ)))^2 := by
  have he : exp (c*ℓ) * exp (-(3*c*ℓ)) = exp (-(c*ℓ))^2 := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hw := zero_le_one.trans (countBox_one R)
  have hc := zero_le_one.trans hC
  have hb : countBox R ^ 3 ≤ 8^3*(1+(R:ℝ))^10 := by
    refine (pow_le_pow_left₀ hw (countBox_bound R) 3).trans ?_
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg R)) (by norm_num)) (by norm_num)
  calc
    _ = 384 * countBox R ^ 3 * C * (exp (c*ℓ) * exp (-(3*c*ℓ))) := by
      unfold sumBound costBound siteRate
      ring
    _ ≤ 512 * (8^3*(1+(R:ℝ))^10) * C^2 * exp (-(c*ℓ))^2 := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by norm_num) hb (by positivity)
        (by norm_num)) (le_self_pow₀ hC (by norm_num)) hc (by positivity)) (sq_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
