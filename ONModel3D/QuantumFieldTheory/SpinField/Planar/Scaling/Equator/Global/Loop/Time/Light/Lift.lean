module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Strong

/-! # Complex scalar readings of a real matrix state -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift

open UniqueCFT.Entropy

variable {I J : Type*} [Fintype I] [Fintype J]

def expect (ρ : Matrix I I ℝ) (X : Matrix I I ℂ) : ℂ :=
  (ρ.map Complex.ofReal * X).trace

def triple (ρ : Matrix (I × J) (I × J) ℝ) (X : Matrix (I × J) (I × J) ℂ) :
    ℝ × ℝ × ℝ :=
  ((expect ρ X).re,(expect ρ (star X * X)).re,(expect (Mutual.product ρ) (X * star X)).re)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift
end
