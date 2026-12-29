module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Vacuum

/-! A single coefficient before the sum over bond positions, with
the order-twelve vacuum subtraction applied to every labelled word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal)
open scoped Topology

variable {k n : ℕ}

def kernel (ν : State) (S : LatticeFamily) (p : RealTest)
    (M R : ℕ) (hr : 0 < R) (X : Config 2 (k+k)) (x : Fin n → LatticeBond) : ℝ :=
  ∫ σ, Dose.Cumulant.corrected ν (Unit.T ν) (M+1) R 12 x Finset.univ σ *
    insertion ν S p R hr X σ ∂ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end
