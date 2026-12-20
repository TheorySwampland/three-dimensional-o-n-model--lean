module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating the complex exponential series against a continuous weight,
continuity/cone-source.md, lines 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ] {W V : Ω → ℂ}

theorem hasSum_exp_integral (hW : Continuous W) (hV : Continuous V) (t : ℝ) :
    HasSum (fun n : ℕ => ((t^n / n.factorial : ℝ) : ℂ) * (∫ z, (V z)^n * W z ∂μ))
      (∫ z, Complex.exp ((t : ℂ) * V z) * W z ∂μ) := by
  let U (z : Ω) := (t : ℂ) * V z
  have hu : Continuous U := continuous_const.mul hV
  let term (n : ℕ) (z : Ω) := (U z ^ n / n.factorial) * W z
  let bound (n : ℕ) (z : Ω) := (‖U z‖ ^ n / n.factorial) * ‖W z‖
  have hb (z : Ω) : HasSum (fun n => bound n z) (Real.exp ‖U z‖ * ‖W z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖U z‖).mul_right ‖W z‖
  have he (n : ℕ) : ((t^n / n.factorial : ℝ) : ℂ) * (∫ z, (V z)^n * W z ∂μ) =
      ∫ z, term n z ∂μ := by
    rw [← integral_const_mul]
    simp only [term, U, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      div_mul_eq_mul_div, mul_assoc]
  simp_rw [he]
  refine hasSum_integral_of_dominated_convergence bound
    (fun n => (((hu.pow n).div_const _).mul hW).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => (hb z).summable) ?_ (Eventually.of_forall fun z => ?_)
  · simp only [term, bound, norm_mul, norm_div, norm_pow, Complex.norm_natCast, le_refl]
  · simp_rw [fun z => (hb z).tsum_eq]
    exact (hu.norm.rexp.mul hW.norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  · rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (U z)).mul_right (W z)

theorem tsum_exp_integral (hW : Continuous W) (hV : Continuous V) (t : ℝ) :
    (∑' n : ℕ, ((t^n / n.factorial : ℝ) : ℂ) * (∫ z, (V z)^n * W z ∂μ)) =
      ∫ z, Complex.exp ((t : ℂ) * V z) * W z ∂μ :=
  (hasSum_exp_integral μ hW hV t).tsum_eq

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
