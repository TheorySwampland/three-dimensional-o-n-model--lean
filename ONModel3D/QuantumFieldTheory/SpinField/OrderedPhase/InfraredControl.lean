module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian

/-! Stationarity and the centered Green-form bound used in the joint
long-wave limit of embedding/polynomial.md. For an image law the positive
parameter represents a bound on fluctuations, with no DLR assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Infrared

structure InfraredControl {N : ℕ+} (δ : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  stationary : IsTranslationInvariant ν
  bound : ∀ (f : Source N) (t : ℝ),
    (∫ σ, Real.exp (t * centered ν f σ) ∂ν.toMeasure) ≤
      Real.exp (t^2 * (greenForm f / δ) / 2)

theorem InfraredControl.of_ergodic {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) : InfraredControl β ν :=
  ⟨he.2.1,centered_exponential_bound he hβ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
