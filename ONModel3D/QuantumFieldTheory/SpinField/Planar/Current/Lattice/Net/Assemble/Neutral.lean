module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Close.Result

/-!
# A neutral vector of dimension two is zero

The symmetric approximations exist for every exponential in front of the
plane, so the uniqueness statement has no further input.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (flip flip_flip)
open scoped Topology RealInnerProductSpace
open Stress.Fixed.Construction.Displacement (Report.SingleBox)
open Stress.Shear.Net
open Current.Lattice.Unique (Approximates VectorKernel Neutral)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem approximates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Current.BoundedTwist)
    (hs : Report.SingleBox ν) : Approximates (Window.regular hν hS h) h.reconstruction :=
  fun f hf hp F hF => exists_approximant hν hS h hw hs f hf hp F hF

theorem neutral_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Current.BoundedTwist)
    (hs : Report.SingleBox ν) {D : VectorKernel} {v : Fin 3 → Stress.Shear.Positive.Magnetic K Δ}
    (hD : Neutral K Δ D v) : v = 0 :=
  Unique.neutral_zero hν hS h hw (approximates hν hS h hw hs) hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
