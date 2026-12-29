module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Trial

/-! Observables of small support tested at fixed integer ratios along a
sequence of rows. The temperature may change with the index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical NonGaussian Filter MeasureTheory
open scoped Topology

/-- Continuous observables supported on a vanishing fraction of the
sampling length, bounded on all smaller walls and small at one mirror. -/
structure Trial (θ : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ → ℕ)
    (X : ℕ → Observable) : Prop where
  large : Tendsto n atTop atTop
  continuous : ∀ j, Continuous (X j)
  support : ∀ j, DependsOn (X j) (box (r j) : Set Site)
  small : ∀ k : ℕ, ∀ᶠ j in atTop, k * r j ≤ n j
  bounded : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ᶠ j in atTop, prediction (θ j) (X j) (n j / k) ≤ C
  vanishes : Tendsto (fun j => mirror (μ j) (X j) (n j / 4)) atTop (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
