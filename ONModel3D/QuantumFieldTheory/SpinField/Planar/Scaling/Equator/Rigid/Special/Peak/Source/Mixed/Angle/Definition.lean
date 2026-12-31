module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Local positivity in the coordinate and diagonal planes. The
angle change uses the same homogeneous degree minus six in both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

/-- Positivity of the translation kernel on one interval. -/
def LocalPositive (f : ℝ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι] (c x : ι → ℝ),
    (∀ i, |x i| < δ) → 0 ≤ ∑ i, ∑ j, c i * c j * (f (x i - x j)).re

def normal (f : ℂ → ℂ) (z : ℂ) : ℂ := (1+z^2)^3 * f z

def diagonal (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  normal f ((1+(x:ℂ))/(1-(x:ℂ))) / (1+(x:ℂ)^2)^3

def strip : Set ℂ := {z | |z.im| < 1}

structure Slice (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f strip
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| < 1 → ‖f z‖ ≤ C / (1 - |z.im|)^6
  real : ∀ x : ℝ, (f x).im = 0
  even : ∀ x : ℝ, f (-(x:ℂ)) = f x
  reciprocal : ∀ x : ℝ, 0 < x → f (x:ℂ) = f ((x:ℂ)⁻¹) / (x:ℂ)^6

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
