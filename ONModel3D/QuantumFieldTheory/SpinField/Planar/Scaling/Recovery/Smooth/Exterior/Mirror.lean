module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import MaximalCorrelation.LongScale

/-!
# Reflection of a centered magnetic reading

The equal-radius correlation bound is applied to the reading and
its image across a coordinate plane. The coefficient depends on
the variance in the full lattice state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction.Displacement
open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 axisReflection long_equal_radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ} {X : Observable}

private theorem image_distance (s : ℕ) :
    dist 0 ((Normal.axis 2).mirror (2*s) 0) = 2 * (s:ℝ) := by
  rw [Normal.axis_mirror,dist_zero_left]
  have he : axisReflection 2 (2*s) 0 = Pi.single 2 (2*(s:ℤ)) := by
    funext i
    by_cases h : i = 2
    · simp [h,axisReflection]
    · simp [h,axisReflection]
  rw [he,Pi.norm_single,Int.norm_eq_abs]
  push_cast
  exact abs_of_nonneg (by positivity)

theorem mirror_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hx : (∫ σ, X σ ∂ν.toMeasure) = 0) (hs : 0 < s) :
    Real.sqrt s * Shell.mirror ν X s ≤
      Real.sqrt (150 * (1 + (r:ℝ))) * Real.sqrt (variance X ν.toMeasure) := by
  have hμ := (Threshold.reflected hν).1
  have hl : IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) X :=
    hX.mono fun _ hu => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact mem_box_norm.mp hu
  have hp := (Normal.axis 2).mirror_preserving hμ (2*s)
  have hd : 0 < dist 0 ((Normal.axis 2).mirror (2*s) 0) := by
    rw [image_distance]
    positivity
  have hc := long_equal_radius.image_le hμ hp ((Normal.axis 2).mirror_isometry _) hd hl
  rw [covariance_eq_sub hX.memLp (hX.pullback hp).memLp, hx, zero_mul, sub_zero,
    image_distance,Normal.axis_mirror] at hc
  simp only [Pi.mul_apply] at hc
  rw [Shell.mirror, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (Nat.cast_nonneg s)).trans_eq ?_
  have : (0:ℝ) < s := by positivity
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
