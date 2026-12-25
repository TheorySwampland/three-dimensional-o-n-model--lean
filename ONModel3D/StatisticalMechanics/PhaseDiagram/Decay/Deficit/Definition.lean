module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! The fourth-order deficit at fast records of the second charge, the
statement of non-gaussianity/positive/active.md (1). The radii are dyadic,
one exponent is fixed, and the smooth window may depend on the record constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+}

/-- A nonzero nonnegative smooth window of compact support. -/
structure IsWindow (φ : RealTest) : Prop where
  nonneg : ∀ x, 0 ≤ φ x
  compact : HasCompactSupport (⇑φ)
  nonzero : φ ≠ 0

/-- The `i`-th component summed with the window `φ` at the radius `R`. -/
def windowField (φ : RealTest) (i : Fin N) (R : ℕ) (σ : SpinConfiguration N) : ℝ :=
  ∑' x : Site, φ (latticePoint ((R:ℝ)⁻¹) x) * (σ x).val i

/-- At the fast records of the second charge the fourth moment of the window
stays below three times the square of the variance by a fixed fraction. -/
def HasDeficit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1/10 ∧ ∀ C : ℝ, ∃ φ : RealTest, IsWindow φ ∧
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, IsRecord (double i j ν) (1+η) C (2^n) →
      c * (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν.toMeasure)^2 ≤
        (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν.toMeasure)^2 -
          (∫ σ, windowField φ i (2^n) σ ^ 4 ∂ν.toMeasure) / 3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
