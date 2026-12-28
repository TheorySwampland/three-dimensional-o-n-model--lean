module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! # Conditional entropy of a finite set of true spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

/-- The conditional density at the observed pattern relative to product Haar measure. -/
def density (U : Finset Site) (σ : SpinConfiguration 2) : ℝ :=
  conditionalDensity betaChi U σ (read U σ)

/-- Entropy in the finite region given all exterior spins. -/
def E (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site) : ℝ :=
  -(∫ σ, Real.log (density U σ) ∂ν.toMeasure)

/-- Entropy of the unconditional marginal in the same units. -/
def marginalEntropy (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Finset Site) : ℝ :=
  -(∫ σ, Real.log (windowDensity 2 B (betaChi, ν) (read B σ)) ∂ν.toMeasure)

def record (t : ℕ) : SpinConfiguration 2 → Pattern 2 (cubeWall t) := read (cubeWall t)

def info (r t : ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : ℝ≥0∞ :=
  information (box r) ν (record t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
