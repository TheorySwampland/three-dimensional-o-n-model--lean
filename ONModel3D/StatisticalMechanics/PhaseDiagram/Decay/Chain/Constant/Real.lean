module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Charge

/-! The real part of a word has its mean, the imaginary part has mean zero, item 7 of the
survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_part (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (W : List Atom) :
    (∫ σ, (value i j ν R W σ).re ∂ν.toMeasure) = mean i j ν R W ∧
      (∫ σ, (value i j ν R W σ).im ∂ν.toMeasure) = 0 := by
  have h1 := integral_value (R := R) h hij W
  constructor
  · exact integral_re (integrable_value i j ν R W)
  · have h2 := integral_im (integrable_value i j ν R W)
    rw [h1] at h2
    exact h2.trans (Complex.ofReal_im (mean i j ν R W))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
