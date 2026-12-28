module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average

/-! # A short lattice average before taking the divergence

Averaging on whole lattice cells preserves the cubic symmetries. The
eighth power keeps the displacement small compared to the report mesh.
The two opposite faces then determine the cost of a first difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction

def smooth (l : ℕ) (U : Raw) : Raw :=
  fun σ i j => Displacement.average (box l) id (fun τ => U τ i j) σ

def radius (h : ℕ → ℝ) (n : ℕ) : ℕ := ⌊n * h n ^ 8⌋₊

def reading (U : Mesh.Network) (h : ℕ → ℝ) (A : ℝ) (n : ℕ) : Raw :=
  smooth (radius h n) (Mesh.sample U h A n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
