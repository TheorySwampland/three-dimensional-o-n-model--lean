module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Gradient
import Mathlib.Tactic.FieldSimp

/-! The prefix at R controls the susceptibility on the larger cube
used for reflection. The fixed enlargement costs a constant by sliding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower

open MeasureTheory NonGaussian Threshold
open Scaling.Endpoint (power power_eq power_pos)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ}

def boxFactor : ℝ := 1 + slidingConstant * 64 ^ 2

theorem boxFactor_ge_one : 1 ≤ boxFactor := by
  have := slidingConstant_pos
  exact le_add_of_nonneg_right (by positivity)

theorem boxFactor_pos : 0 < boxFactor := zero_lt_one.trans_le boxFactor_ge_one

theorem box_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) :
    boxSum ν (64 * R) ≤ boxFactor * prefixMaximum ν R * power R := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hs := (div_le_iff₀ (by positivity : 0 < ((64 * R : ℕ) : ℝ)^2)).mp
    (boxSum_scale hν hR (show R ≤ 64 * R by omega))
  calc
    _ ≤ slidingConstant * 64 ^ 2 * boxSum ν R := by
      refine hs.trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    _ ≤ boxFactor * (prefixMaximum ν R * (R : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (boxSum_le_prefixMaximum ν hR le_rfl)
        (boxSum_pos hν R).le boxFactor_pos.le
    _ = _ := by rw [power_eq hR, mul_assoc]

/-- No regularity of the outer radius is assumed. -/
theorem prefix_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hr : 0 < r) (hrR : r ≤ 64 * R) :
    boxSum ν r ≤ boxFactor * prefixMaximum ν R * power r := by
  rcases le_total r R with h | h
  · rw [power_eq hr, mul_assoc]
    have hx := boxSum_le_prefixMaximum ν hr h
    exact hx.trans (le_mul_of_one_le_left ((boxSum_pos hν _).le.trans hx) boxFactor_ge_one)
  refine ((boxSum_mono hν hrR).trans (box_bound hν hR)).trans ?_
  rw [power_eq hr, power_eq hR]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num))
    (mul_nonneg boxFactor_pos.le (zero_le_one.trans (one_le_prefixMaximum hν hR)))

def axialFactor : ℝ := 1 + pointDecayConstant * boxFactor

theorem axialFactor_ge_one : 1 ≤ axialFactor := by
  have := pointDecayConstant_pos
  have := boxFactor_pos
  exact le_add_of_nonneg_right (by positivity)

theorem axialFactor_pos : 0 < axialFactor := zero_lt_one.trans_le axialFactor_ge_one

theorem axial_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hr : 0 < r) (hrR : r ≤ 64 * R) :
    axial ν r ≤ axialFactor * prefixMaximum ν R / power r := by
  have hp : power r ^ 2 = (r : ℝ) ^ 3 := by
    rw [power, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hx := prefix_bound hν hR hr hrR
  calc
    _ ≤ pointDecayConstant * boxSum ν r / (r : ℝ) ^ 3 := axial_upper hν hr
    _ ≤ pointDecayConstant * (boxFactor * prefixMaximum ν R * power r) / (r : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx pointDecayConstant_pos.le)
        (by positivity)
    _ = pointDecayConstant * boxFactor * prefixMaximum ν R / power r := by
      rw [← hp, ← mul_assoc, ← mul_assoc, sq, mul_div_mul_right _ _ (power_pos hr).ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans (one_le_prefixMaximum hν hR))) (power_pos hr).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower
end
