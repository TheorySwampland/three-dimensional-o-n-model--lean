module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Control
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional Pinsker bound for the actual report. The two joint laws
retain the common observation variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace.CountableOrCountablyGenerated Ω E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ η : Kernel Ω E} [IsMarkovKernel κ] [IsMarkovKernel η]

theorem variation_joint (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    (∫ x, tvDist (κ x) (η x) ∂μ) = tvDist (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  have hr : (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) =ᵐ[μ ⊗ₘ η] fun p => κ.rnDeriv η p.1 p.2 :=
    rnDeriv_measure_compProd_right μ κ η
  have hi : Integrable (fun p => |1 - ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal|) (μ ⊗ₘ η) :=
    ((integrable_const _).sub Measure.integrable_toReal_rnDeriv).abs
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac h, Measure.integral_compProd hi]
  refine integral_congr_ae ?_
  filter_upwards [h.kernel_of_compProd, Measure.ae_ae_of_ae_compProd hr] with x hx hx'
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac hx]
  refine integral_congr_ae ?_
  filter_upwards [hx', Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)]
    with y hy hy'
  simp only [hy, hy']

theorem conditional_pinsker (h : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ⊤) :
    (∫ x, tvDist (κ x) (η x) ∂μ) ^ 2 ≤
      2 * (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)).toReal := by
  rw [variation_joint (klDiv_ne_top_iff.mp h).1]
  exact pinsker h

theorem conditional_variation_le {d : ℝ} (hd : 0 ≤ d)
    (h : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ENNReal.ofReal (d^2 / 2)) :
    (∫ x, tvDist (κ x) (η x) ∂μ) ≤ d := by
  have hk := conditional_pinsker (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  exact (sq_le_sq₀ (integral_nonneg fun _ => tvDist_nonneg) hd).mp (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
