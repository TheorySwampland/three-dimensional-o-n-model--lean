module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth

/-! A family of centered readings of a single lattice cube. The
absolute bound is on the sum over the whole family. A single
reflection estimate is charged at each radius, before summing the
radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)

structure Family (ν : State) (r : ℕ) {ι : Type} [Fintype ι] (X : ι → Observable) : Prop where
  continuous : ∀ i, Continuous (X i)
  localize : ∀ i, DependsOn (X i) (box r : Set Site)
  centered : ∀ i, (∫ σ, X i σ ∂ν.toMeasure) = 0
  even : ∀ i σ, X i (rotateConfig (XY.spinMul (-1)) σ) = X i σ
  bound : ∀ σ, ∑ i, |X i σ| ≤ 2

def Mirrors (ν : State) (k : ℕ) (B : ℝ) : Prop :=
  ∀ r h : ℕ, 1 ≤ r → k*r ≤ h → ∀ {ι : Type} [Fintype ι] (X : ι → Observable),
    Family ν r X → (∑ i, mirror ν (X i) h) ≤ B * (amplitude ν h / amplitude ν r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
