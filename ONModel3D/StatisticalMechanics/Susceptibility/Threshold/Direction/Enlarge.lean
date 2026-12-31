module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Growth

/-! Paying for a fixed enlargement of the inner radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open MeasureTheory QuantumFieldTheory.SpinField

variable {β C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    [NonGaussian.IsBoundaryPhase β] {K r : ℕ}

theorem Growth.enlarge (hg : Growth ν C) (hν : IsFreeBoundaryState β ν)
    (b : Bool) (hK : 0 < K) (hr : 0 < r) (s : ℕ) :
    weight ν b (K*r) s ≤ C * (K:ℝ)^(7/4:ℝ) * weight ν b r s := by
  have h := hg.bound b r r (K*r) hr (Nat.le_mul_of_pos_left _ hK)
  rw [weight_self hν b hr,Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'] at h
  refine (le_mul_of_one_le_left (weight_nonneg ν b (K*r) s) h).trans_eq ?_
  rw [mul_assoc _ (weight ν b r (K*r)),weight_mul hν b r s (Nat.mul_pos hK hr)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
