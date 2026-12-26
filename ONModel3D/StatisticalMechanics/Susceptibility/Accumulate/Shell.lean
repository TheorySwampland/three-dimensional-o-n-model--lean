module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Box
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell

/-! Double a radius of the form `3*r` so that the axial estimate at the
inner boundary is exactly the mask estimate for the sink at scale `r`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate

open QuantumFieldTheory.SpinField
open NonGaussian.Threshold (free_at_chi)
open Planar.IntegerCharge.Growth.Stop (sink)
open Moment (X)
open Mask (G density amplitude)

variable {r : ℕ}

theorem X_mono : Monotone X := NonGaussian.Threshold.boxSum_mono free_at_chi

/-- The shell mass is at most a volume factor times the axial reading. -/
theorem shell (hr : 1 ≤ r) :
    X (6*r) - X (3*r) ≤ 5832 * (r:ℝ)^3 * G (sink r) := by
  have hx := Power.X_pos (6*r)
  have he : X (3*r) ≤ X (3*r) / X (6*r) * X (6*r) := (div_mul_cancel₀ _ hx.ne').symm.le
  have h := NonGaussian.Threshold.axial_lower_of_shell free_at_chi
    (by omega : 0 < 6*r) (by omega : 3*r ≤ 6*r) (q := X (3*r) / X (6*r)) he
  change (1 - X (3*r) / X (6*r)) / 27 * (X (6*r) / ((6*r : ℕ) : ℝ)^3) ≤ G (sink r) at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), div_mul_eq_mul_div, sub_mul,
    div_mul_cancel₀ _ hx.ne', one_mul, div_le_iff₀ (by norm_num)] at h
  push_cast at h
  exact h.trans_eq (by ring)

def rate (r : ℕ) := (2 + Real.log r) / (r : ℝ)^(3/2 : ℝ)

theorem rate_nonneg (hr : 1 ≤ r) : 0 ≤ rate r := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hr)
  unfold rate
  positivity

theorem amplitude_eq (hr : 1 ≤ r) :
    (r : ℝ)^3 * (density r * amplitude r * (1 + Real.log r) + density r ^ 2 * X r) =
      X r ^ 2 * ((1 + Real.log r + amplitude r) / (r:ℝ)^(3/2 : ℝ)) := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hq : (r : ℝ)^3 = ((r : ℝ)^(3/2 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast _ 3]
    norm_num
  rw [density, amplitude, hq]
  field_simp

theorem small (hr : 1 ≤ r) (ha : amplitude r ≤ 1) :
    (r : ℝ)^3 * (density r * amplitude r * (1 + Real.log r) + density r ^ 2 * X r) ≤
      X r ^ 2 * rate r := by
  rw [amplitude_eq hr, rate]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [ha])
    (by positivity)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate
end
