module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Domination
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Summing the tilted covariance comparison over pairs of shifts,
continuity/small.md, lines 68–75. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Longitudinal
open StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState cov_shift mem_shift shift_shift)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {W H X : SpinConfiguration N → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem covariance_offset (hr : IsReflectionPositiveState μ)
    (hW : MemLp W 2 μ) (hX : MemLp X 2 μ) (x y : Site) :
    covariance (W ∘ shift x) (X ∘ shift y) μ =
      covariance W (X ∘ shift (y - x)) μ := by
  have h := cov_shift hr x hW (mem_shift hr (y - x) hX)
  rw [shift_shift, add_sub_cancel] at h
  exact h

theorem window_tilt_nonneg (hr : IsReflectionPositiveState μ)
    (hW : Continuous W) (hH : Continuous H) (hX : Continuous X)
    (h : ∀ a : Site, (∫ σ, W σ ∂μ) * (∫ σ, W σ * H σ * X (shift a σ) ∂μ) ≥
      (∫ σ, W σ * H σ ∂μ) * (∫ σ, W σ * X (shift a σ) ∂μ)) (R : ℕ) :
    0 ≤ (∫ σ, W σ ∂μ) * windowCov μ R (W * H) X -
      (∫ σ, W σ * H σ ∂μ) * windowCov μ R W X := by
  have hw : MemLp W 2 μ := hW.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hwh : MemLp (W * H) 2 μ := (hW.mul hH).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hx : MemLp X 2 μ := hX.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [sub_nonneg, windowCov_eq_of_memLp hr hw hx, windowCov_eq_of_memLp hr hwh hx,
    ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hy : MemLp (X ∘ shift (y - x)) 2 μ := mem_shift hr (y - x) hx
  rw [covariance_offset hr hw hx, covariance_offset hr hwh hx,
    covariance_eq_sub hw hy, covariance_eq_sub hwh hy,
    mul_sub, mul_sub, mul_left_comm (∫ σ, W σ * H σ ∂μ) (∫ σ, W σ ∂μ)]
  exact sub_le_sub (h (y - x)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
