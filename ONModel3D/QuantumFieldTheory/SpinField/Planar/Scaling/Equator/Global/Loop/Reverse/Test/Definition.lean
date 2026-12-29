module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Upper

/-! Pair an angular observable with the fixed time test and average it over a translated interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real
open scoped Topology
open Potential.Radial (test)

def pair (a : ℕ) (f : ℝ → ℝ) := ∫ s in Potential.band (a+1), test a s * f s

def drift (f : ℝ → ℝ) (c l s : ℝ) := ∫ z in Ioo 0 l, f (s+c+z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
