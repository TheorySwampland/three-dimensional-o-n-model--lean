module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period

/-!
# Separated limits from the quadratic transfer

The bounds on the bond current and on the magnetic unit follow from the
twist estimate. The remaining inputs are the recovery of one box and the
quadratic transfer in the determinant sector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {L : Insertion} {Δ C B : ℝ}

theorem input_of_current (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hJ : IsLatticeCurrent ν S z μ K Δ C G L) : Input ν S z μ M W K Δ G where
  free := hν
  raw := hS
  limit := h
  twist := ht
  bond := (Stress.Fixed.Gap.Screen.Period.boundedMirror hν ht).predictions hν ht
  box := hs
  separated := hJ.separated
  conformal := hJ.continuum.kernel.conformal
  threePoint := hJ.continuum.kernel.threePoint

theorem replaces_of_current (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hq : QuadraticTransfer) (hJ : IsLatticeCurrent ν S z μ K Δ C G L)
    (hB : SpinPairMeasurement ν K Δ C B G) : Replaces ν :=
  replaces (input_of_current hν hS h ht hs hJ) hB hq

/-- The two signs and all mixed limits with independent pairs. -/
theorem separated_of_transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hq : QuadraticTransfer) (hJ : IsLatticeCurrent ν S z μ K Δ C G L)
    (hB : SpinPairMeasurement ν K Δ C B G) :
    (∀ ξ : Site, ξ ≠ 0 → 0 < twoPoint ν ξ) ∧
    (∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n) ∧ HasMixedLimit ν z G := by
  have hi := input_of_current hν hS h ht hs hJ
  exact ⟨(signs hν hB).1, (signs hν hB).2, hasMixedLimit hν ht hi.bond
    (spin_of_twist hν hS h ht) (replaces hi hB hq) hJ.separated hi.conformal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
