module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! Exact scale ratios for odd magnetic observations. The additional
factor in the spatially odd sector is the ratio of the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open MeasureTheory QuantumFieldTheory.SpinField
open NonGaussian.Threshold (axial axial_pos axial_antitone)

/-- `b = true` selects the sector that is also odd under a spatial mirror. -/
def weight (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Bool) (s h : ℕ) : ℝ :=
  (if b then (s : ℝ) / h else 1) * (Real.sqrt (axial ν h) / Real.sqrt (axial ν s))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : ℝ}
  [NonGaussian.IsBoundaryPhase β] {s r h : ℕ}

theorem weight_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Bool) (s h : ℕ) :
    0 ≤ weight ν b s h := by
  unfold weight
  split <;> positivity

theorem weight_pos (hν : IsFreeBoundaryState β ν) (b : Bool) (hs : 0 < s) (hh : 0 < h) :
    0 < weight ν b s h := by
  have hs' := axial_pos hν s
  have hh' := axial_pos hν h
  unfold weight
  split <;> positivity

theorem weight_self (hν : IsFreeBoundaryState β ν) (b : Bool) (hs : 0 < s) :
    weight ν b s s = 1 := by
  rw [weight, div_self (Real.sqrt_pos.mpr (axial_pos hν s)).ne', mul_one]
  simp [div_self (Nat.cast_pos.mpr hs : 0 < (s:ℝ)).ne']

theorem weight_mul (hν : IsFreeBoundaryState β ν) (b : Bool) (s h : ℕ) (hr : 0 < r) :
    weight ν b s r * weight ν b r h = weight ν b s h := by
  have ha := (Real.sqrt_pos.mpr (axial_pos hν r)).ne'
  have hr' := (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'
  unfold weight
  rw [mul_mul_mul_comm, mul_comm (Real.sqrt _ / _), div_mul_div_cancel₀ ha]
  split
  · rw [div_mul_div_cancel₀ hr']
  rw [one_mul]

theorem weight_anti (hν : IsFreeBoundaryState β ν) (b : Bool) (s : ℕ)
    (hr : 0 < r) (hh : r ≤ h) : weight ν b s h ≤ weight ν b s r := by
  unfold weight
  refine mul_le_mul ?_ (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (axial_antitone hν hh)) (Real.sqrt_nonneg _)) (by positivity) ?_
  · split
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hr)
        (Nat.cast_le.mpr hh)
    exact le_rfl
  split <;> positivity

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
