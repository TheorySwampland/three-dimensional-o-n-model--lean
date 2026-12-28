module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Definition

/-! Finite free-volume comparison for two separated families of
sign-even readings. Each covariance uses the actual finite marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open Stress.Fixed
open Plan.Scale (State Growth)
open Smoothing.Spacing (Family Mirrors)

def Finite (ν : State) (k : ℕ) (B : ℝ) : Prop :=
  ∀ r d : ℕ, 1 ≤ r → k*r ≤ d → ∀ x : Site, 4 * (d:ℝ) ≤ ‖x‖ →
    ∀ Λ : Finset Site, neighborhood (box d) ⊆ Λ →
      neighborhood (move x (box d)) ⊆ Λ →
    ∀ {ι : Type} [Fintype ι] (X Y : ι → Observable), Family ν r X →
    (∀ i, Continuous (Y i)) → (∀ i, DependsOn (Y i) (move x (box r) : Set Site)) →
    (∀ i σ, Y i (rotateConfig (XY.spinMul (-1)) σ) = Y i σ) →
    (∀ σ, ∑ i, |Y i σ| ≤ 2) →
    let μ := (XY.freeLaw betaChi Λ).toMeasure
    (∑ i, Real.sqrt |(∫ σ, X i σ * Y i σ ∂μ) -
      (∫ σ, X i σ ∂μ) * (∫ σ, Y i σ ∂μ)|) ≤ B * (amplitude ν d / amplitude ν r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror
end
