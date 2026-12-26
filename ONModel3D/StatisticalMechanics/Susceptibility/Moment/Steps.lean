module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition

/-! The two windows at the free XY threshold, in the form needed for dyadic iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Moment

open MeasureTheory Filter PhaseDiagram
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.NonGaussian (betaChi)

def mass (h : ℝ) := ∑' x, fieldKernel betaChi (N := 2) 0 1 h x

def Steps (C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ r : ℕ, 1 ≤ r →
    (h^2 * (r:ℝ)^3 * X r ≤ 1 → X r ≤ C * (1 + mass h)) ∧
    (1 ≤ h^2 * (r:ℝ)^3 * X r → X (2*r) ≤ X r * (1 + C*r*planar betaChi h))

def Lower : Prop :=
  ∀ A : ℝ, 1 < A → A < 3/2 → ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c*(R:ℝ)^A ≤ X R

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Moment
end
