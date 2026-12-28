module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Instance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Field

/-!
# Quadratic transfer in the determinant sector

Two windows with odd color counts lose the square of the ratio of radii.
Hence every bounded reading with the determinant character, odd under a
lattice inversion, loses two powers of the radius in the first absolute
moment. The premises are the scaling limit, the bounded twist response and
the report of one box.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- The estimate for two windows with odd color counts. -/
theorem oddDetection (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist) : OddDetection ν :=
  oddDetection_of_source hν hS hl ht fun _ _ _ _ _ _ he =>
    he.source hν hS hl ht (Ward.wardBound he hν hS hl ht)

/-- Quadratic transfer with a half-integral center of inversion. -/
theorem quadratic_transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hs : Displacement.Report.SingleBox ν) : PointSplitting.QuadraticTransfer :=
  quadraticTransfer hν ht hs (oddDetection hν hS hl ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
