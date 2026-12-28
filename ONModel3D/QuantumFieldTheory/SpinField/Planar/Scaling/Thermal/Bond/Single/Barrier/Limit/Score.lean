module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing a bounded prediction perturbs its quadratic objective by a controlled first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

open MeasureTheory Stress.Fixed Filter

variable {Ω : Type} [MeasurableSpace Ω] {F G H : Ω → ℝ} {C : ℝ}

def score (F G : Ω → ℝ) (ω : Ω) := 2 * (F ω * G ω) - G ω * G ω

theorem score_test (hf : Gap.Report.Test F C) (hg : Gap.Report.Test G 1) :
    Gap.Report.Test (score F G) (2 * C + 1) := by
  refine ⟨(measurable_const.mul (hf.1.mul hg.1)).sub (hg.1.mul hg.1), fun ω => ?_⟩
  have h := (hf.mul hg).2 ω
  have h' := (hg.mul hg).2 ω
  rw [mul_one] at h h'
  refine (abs_sub _ _).trans (add_le_add ?_ h')
  rw [abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left h zero_le_two

theorem score_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Gap.Report.Test F C) (hg : Gap.Report.Test G 1) :
    (∫ ω, score F G ω ∂μ) =
      2 * (∫ ω, F ω * G ω ∂μ) - ∫ ω, G ω * G ω ∂μ := by
  unfold score
  rw [integral_sub (((hf.mul hg).integrable μ).const_mul (2 : ℝ))
    ((hg.mul hg).integrable μ), integral_const_mul]

private theorem pointwise {x y z : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    2 * (x * y) - y * y ≤ 2 * (x * z) - z * z + (2 * C + 2) * |y - z| := by
  have h : |2 * x - (y + z)| ≤ 2 * C + 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left hx zero_le_two
    · exact (abs_add_le _ _).trans ((add_le_add hy hz).trans_eq one_add_one_eq_two)
  have hi := (le_abs_self ((2 * x - (y + z)) * (y - z))).trans
    ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  linarith only [hi]

theorem score_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : Gap.Report.Test F C) (hg : Gap.Report.Test G 1) (hh : Gap.Report.Test H 1) :
    (∫ ω, score F G ω ∂μ) ≤
      (∫ ω, score F H ω ∂μ) + (2 * C + 2) * ∫ ω, |G ω - H ω| ∂μ := by
  have hi := (score_test hf hh).integrable μ
  have h' : Integrable (fun ω => |G ω - H ω|) μ :=
    ((hg.integrable μ).sub (hh.integrable μ)).abs
  rw [← integral_const_mul, ← integral_add hi (h'.const_mul _)]
  exact integral_mono ((score_test hf hg).integrable μ) (hi.fun_add (h'.const_mul _))
    (fun ω => pointwise (hf.2 ω) (hg.2 ω) (hh.2 ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
end
