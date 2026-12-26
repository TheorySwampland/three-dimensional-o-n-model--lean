module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Test

/-! Absolute value of the signed statistic. A single scalar test is used for each sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram
open Five.Change (Moment)
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  {μ ν : Measure Ω} {D B : ℝ} {R : Ω → S} {θ : Ω → V → Circle}
  {χ : E → XY.Charge V} {A : S → E → ℝ}
variable (ξ : J → XY.Charge V)

omit [Fintype V] in
theorem complexScore_neg (w : J → ℂ) (y : V → Circle) :
    complexScore ξ (-w) y = -complexScore ξ w y := by
  simp only [complexScore, Pi.neg_apply, neg_mul, Complex.neg_re, Finset.sum_neg_distrib]

variable (g : Projects μ R θ χ A) [IsProbabilityMeasure μ]
include g

theorem Projects.absolute (hD : Shift.Entropy ν μ D)
    {w : S → J → ℂ} (hw : Measurable w) (hi : ∀ j, Integrable (fun ω => ‖w (R ω) j‖) ν) :
    |∫ ω, complexScore ξ (w (R ω)) (θ ω) ∂ν| ≤
      D + ∫ ω, payment χ ξ (A (R ω)) (fun j => ‖w (R ω) j‖) ∂ν := by
  refine abs_le.mpr ⟨neg_le.mp ?_, g.test ξ hD hw hi⟩
  have he : Measurable (fun r => -w r) := hw.neg
  have hn (j : J) : Integrable (fun ω => ‖(-w (R ω)) j‖) ν := by
    simpa only [Pi.neg_apply, norm_neg] using hi j
  simpa only [complexScore_neg, integral_neg, Pi.neg_apply, norm_neg] using g.test ξ hD he hn

theorem Projects.cosine (hD : Shift.Entropy ν μ D)
    {b : S → J → ℝ} (hb : Measurable b) (hi : ∀ j, Integrable (fun ω => b (R ω) j) ν) :
    |∫ ω, ∑ j, b (R ω) j * XY.re (ξ j (θ ω)) ∂ν| ≤
      D + ∫ ω, payment χ ξ (A (R ω)) (fun j => |b (R ω) j|) ∂ν := by
  let w (r : S) (j : J) := (b r j : ℂ)
  have hw : Measurable w :=
    Measurable.of_eval fun j => Complex.continuous_ofReal.measurable.comp
      ((measurable_pi_apply j).comp hb)
  have he (j : J) : Integrable (fun ω => ‖w (R ω) j‖) ν := by
    simpa only [w, Complex.norm_real, Real.norm_eq_abs] using (hi j).abs
  simpa only [w, complexScore_real, score, Pi.one_apply, mul_one,
    Complex.norm_real, Real.norm_eq_abs] using g.absolute ξ hD hw he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
