module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Profile

/-! The statements which the comparison of two scales takes from the module `Selector`,
plateau/selector.md and the smooth replacement of plateau/drift.md, for one boundary state
with quadratic growth of the susceptibility. The consequences P1, P2 and P3 of the growth
are `Frame.frame`, and C1 is `Chain.Regular`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter MeasureTheory
open Ratio (relative Steady Smooth)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+}

/-- The replacement of the double labels by the squares of smoothed ordinary ones, in
mean square and in the units of the radius. The smoothing has the relative width `w⁻¹`. -/
def Replace (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ w₀ : ℕ, 0 < w₀ ∧ ∀ w : ℕ, w₀ ≤ w → ∀ᶠ n : ℕ in atTop,
    ∫ σ, ‖∑ x ∈ box (2 ^ n), (Ratio.Far.seed (2 ^ n) x : ℂ) *
      (coord i j (σ x) ^ 2 / (relative i j ν n : ℂ) -
        (∑ y ∈ box (2 ^ n / w), (Ratio.Far.seed (2 ^ n / w) y : ℂ) * coord i j (σ (x + y))) ^ 2)‖ ^ 2
      ∂ν.toMeasure ≤ δ / 4 ^ n

/-- The outputs of the module `Selector`. -/
structure Selected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  steady : Steady i j ν
  smooth : Smooth i j ν
  replace : Replace i j ν

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
