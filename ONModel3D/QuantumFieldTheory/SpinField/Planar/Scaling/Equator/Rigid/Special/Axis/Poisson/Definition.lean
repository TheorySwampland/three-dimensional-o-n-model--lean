module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Fourier convention in angular frequency and the real Poisson kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory

def transform (f : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (Complex.I * (y:ℂ) * (x:ℂ))

def kernel (b x : ℝ) : ℝ := b / (Real.pi * (b^2 + x^2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
end
