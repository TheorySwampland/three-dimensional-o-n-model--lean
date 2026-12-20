module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Mixed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Moment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The partition function and linear observable after integrating out
one spin, continuity/star.md, lines 15–22. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem field_series {F : Spin N → ℝ} (hf : Continuous F) (H : SpinSpace N) :
    HasSum (fun n : ℕ => (∫ s : Spin N, F s * ⟪s.val, H⟫_ℝ ^ n ∂sphereLaw N) / (n.factorial : ℝ))
      (∫ s : Spin N, F s * Real.exp ⟪s.val, H⟫_ℝ ∂sphereLaw N) := by
  have hx : Continuous (fun s : Spin N => ⟪s.val, H⟫_ℝ) :=
    continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const
  have hexp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  let b (n : ℕ) (s : Spin N) := ‖F s‖ * (‖⟪s.val, H⟫_ℝ‖ ^ n / (n.factorial : ℝ))
  have hb (s : Spin N) : HasSum (fun n => b n s) (‖F s‖ * Real.exp ‖⟪s.val, H⟫_ℝ‖) :=
    (hexp _).mul_left _
  simp_rw [← integral_div, mul_div_assoc]
  refine hasSum_integral_of_dominated_convergence b
    (fun n => (hf.mul ((hx.pow n).div_const _)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => (hb s).summable) ?_
    (Eventually.of_forall fun s => (hexp _).mul_left _)
  · simp only [b, norm_mul, norm_div, norm_pow, Real.norm_natCast, le_refl]
  · simp_rw [fun s => (hb s).tsum_eq]
    exact (hf.norm.mul hx.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_partition (H : SpinSpace N) :
    (∫ s : Spin N, Real.exp ⟪s.val, H⟫_ℝ ∂sphereLaw N) = part N.val (‖H‖ ^ 2) := by
  have h := field_series (F := fun _ => 1) continuous_const H
  simp only [one_mul] at h
  apply h.unique
  rw [← add_zero (part _ _)]
  refine HasSum.even_add_odd ?_ ?_
  · simp only [moment_even]
    exact (coeff_summable N.pos _).hasSum
  · simp only [real_moment_odd, zero_div]
    exact hasSum_zero

theorem integral_field (H v : SpinSpace N) :
    (∫ s : Spin N, ⟪s.val, v⟫_ℝ * Real.exp ⟪s.val, H⟫_ℝ ∂sphereLaw N) =
      ⟪H, v⟫_ℝ * part (N.val+2) (‖H‖ ^ 2) / N.val := by
  have hv : Continuous (fun s : Spin N => ⟪s.val, v⟫_ℝ) :=
    continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const
  apply (field_series hv H).unique
  rw [← zero_add (⟪H, v⟫_ℝ * part _ _ / _)]
  refine HasSum.even_add_odd ?_ ?_
  · simp only [mixed_zero, zero_div]
    exact hasSum_zero
  · simp only [moment_cross]
    exact ((coeff_summable (n := N.val+2) (by omega) _).hasSum.mul_left _).div_const _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
