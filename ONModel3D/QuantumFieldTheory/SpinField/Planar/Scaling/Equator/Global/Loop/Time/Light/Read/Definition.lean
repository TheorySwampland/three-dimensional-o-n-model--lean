module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average

/-! # The difference of two conditional entropy increments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def reading (S : Finset Sweep.Site → ℝ) (A C B : Finset Sweep.Site) :=
  S (A ∪ C) - S C - (S (A ∪ B) - S B)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
