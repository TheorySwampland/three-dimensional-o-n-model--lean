module

public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith

/-! Combine two finite spectral measures without losing the available
variation bound. No disjointness of their supports is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open MeasureTheory

theorem density (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ f : ℝ → ℝ, Integrable f (μ+ν) ∧
      (∫ E, |f E| ∂(μ+ν)) ≤ μ.real Set.univ + ν.real Set.univ ∧
      ∀ F : ℝ → ℝ, Integrable F μ → Integrable F ν →
        (∫ E, F E * f E ∂(μ+ν)) = (∫ E, F E ∂μ) - ∫ E, F E ∂ν := by
  let a (x) := (μ.rnDeriv (μ+ν) x).toReal
  let b (x) := (ν.rnDeriv (μ+ν) x).toReal
  have hu : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hv : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have ha : Integrable a (μ+ν) := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b (μ+ν) := Measure.integrable_toReal_rnDeriv
  refine ⟨fun x => a x - b x, ha.sub hb,?_,?_⟩
  · rw [← Measure.integral_toReal_rnDeriv hu,← Measure.integral_toReal_rnDeriv hv,
      ← integral_add ha hb]
    refine integral_mono (ha.sub hb).abs (ha.add hb) fun x => ?_
    change |a x - b x| ≤ a x + b x
    have hx : 0 ≤ a x := ENNReal.toReal_nonneg
    have hy : 0 ≤ b x := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro F hF hF'
    have hf := (integrable_toReal_rnDeriv_mul_iff hu).mpr hF
    have hg := (integrable_toReal_rnDeriv_mul_iff hv).mpr hF'
    unfold a b
    simp_rw [mul_comm (F _),sub_mul]
    rw [integral_sub hf hg,integral_toReal_rnDeriv_mul hu,integral_toReal_rnDeriv_mul hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
