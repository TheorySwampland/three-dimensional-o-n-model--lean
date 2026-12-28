module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Definition

/-!
# Longitudinal fields on an ambient finite lattice
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

variable (W : (↥Ω → Circle) → ℝ) (H : Site → ℝ)

def weight : (↥Ω → Circle) → ℝ := W * Pressure.field H

def Z : ℝ := ∫ z, weight W H z ∂XY.product ↥Ω

def m (i : ↥Ω) : ℝ := Twist.average (weight W H) (fun z => XY.re (z i))

def K (i j : ↥Ω) : ℝ :=
  Twist.average (weight W H) (fun z => XY.im (z i) * XY.im (z j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
