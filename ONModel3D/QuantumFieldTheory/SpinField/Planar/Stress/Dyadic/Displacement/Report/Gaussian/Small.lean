module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Test

/-!
# A small overlap error controls every bounded test
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {J : Type} [Fintype J] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → Table I} {d : ℝ}

namespace Frame

variable (A : Frame I J)

theorem fit_of_gap (hS : Measurable S) (hd : 0 ≤ d)
    (hc : Integrable (cross S S) (μ.prod μ))
    (hp : Integrable (cross (A.project S) (A.project S)) (μ.prod μ))
    (he : (∫ p, |cross S S p - cross (A.project S) (A.project S) p| ∂μ.prod μ) ≤ d^2) :
    Fit μ S (A.project S) d := by
  intro B hB f hf
  have hU := A.measurable_project hS
  obtain ⟨F,hF,h⟩ := test_by_numerator (μ := μ) hS hU hf
  obtain ⟨hi,hg⟩ := A.gap_identity hS hF hc hp
  rw [h]
  refine energy_test ((integral_numerator hS hF).sub (integral_numerator hU hF))
    hi (hg.trans_le ?_) hd hB hf
  simp only [mul_sub]
  refine (integral_mono ((integral_cross hc hF hF).sub' (integral_cross hp hF hF))
    (hc.sub' hp).abs (fun p => ?_)).trans he
  · rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (((source_test hF hF).2 p).trans_eq (one_mul _))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
