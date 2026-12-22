module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import NonGaussianQFT.GaussianMoment

/-! A single repeated window suffices to detect a non-Gaussian marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open Critical MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (fourth_moment_eq_of_gaussianLaw)

variable {μ : FieldLaw 2} {e : SpinSpace 2} {f : RealTest}

theorem fourthCumulant_repeat (μ : FieldLaw 2) (e : SpinSpace 2) (f : RealTest) :
    fourthCumulant μ e (fun _ => f) =
      (∫ ω, (ω (directionalTest e f)) ^ 4 ∂μ.toMeasure) -
        3 * (∫ ω, (ω (directionalTest e f)) ^ 2 ∂μ.toMeasure) ^ 2 := by
  simp only [fourthCumulant, wickSum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← sq]
  ring

theorem marginal_of_fourth_ne (hc : IsNondegenerate μ)
    (h : fourthCumulant μ e (fun _ => f) ≠ 0) : HasNonGaussianMarginal μ := by
  let g := directionalTest e f
  refine ⟨g, fun hg => h ?_⟩
  have hx : Measurable (fun ω : Field 2 => ω g) := (continuous_eval_const g).measurable
  rw [fourthCumulant_repeat, sub_eq_zero]
  exact fourth_moment_eq_of_gaussianLaw
    ⟨hx.aemeasurable, IsGaussian.eq_gaussianReal _ hg⟩ (hc.1 g)

/-- The same limit law as in the normalized four-window test. -/
theorem HasStrictDeficit.marginal {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
    (hd : HasStrictDeficit ν F a μ) (hc : IsNondegenerate μ) :
    HasNonGaussianMarginal μ := by
  have h := hd (EuclideanSpace.single (0 : Fin 2) 1)
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one) (fun _ => plateau)
    (fun _ => ⟨plateau_ne_zero, plateau_nonneg⟩)
  exact marginal_of_fourth_ne hc h.2.1.ne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
end
