module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Scalar
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Parallel

/-! Reduction of a mixed spherical moment to the even scalar moment
in continuity/star.md, lines 15–22. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

theorem mixed_moment (H v : SpinSpace N) (k : ℕ) :
    ((N.val : ℝ) + 2*k) * (∫ s : Spin N, ⟪s.val, v⟫_ℝ * ⟪s.val, H⟫_ℝ ^ (2*k+1) ∂sphereLaw N) =
      (2*(k : ℝ)+1) * ⟪H, v⟫_ℝ * (∫ s : Spin N, ⟪s.val, H⟫_ℝ ^ (2*k) ∂sphereLaw N) := by
  by_cases hH : H = 0
  · simp [hH]
  have h := real_moment_step H (2*k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hH))
  rw [mul_left_comm (‖H‖ ^ 2), parallel_moment, mul_left_comm _ ⟪H, v⟫_ℝ, h]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
