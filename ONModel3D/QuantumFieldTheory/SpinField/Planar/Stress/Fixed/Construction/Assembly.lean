module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Calibrated

/-!
# Stress limits from the reference readings

The same center estimate controls the continuum insertion and lattice
contact. The angular and Ward tests are only needed when the continuum
stress tensor has not yet been constructed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

theorem ReferenceValue.lattice (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hD : Calibrated ν Δ B z D) {ε C H : ℝ} (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hl : LatticeCenterTail ν Δ B z D) (hT : IsConformalStressTensor μ K Δ B G T) :
    IsLatticeStressTensor ν S z μ K Δ B G T D :=
  hl.lattice hν hS h hD hT
    (fun _ ha => hv.separated_of_calibrated hν hS h hD hε hf hs
      (spin_of_twist hν hS h ht) (wall_of_twist hν ht) ha)
    fun a ha w hw _ => exterior_of_twist hν ht hD hε hf hs a ha w hw

theorem ReferenceValue.canonical_lattice (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hD : Calibrated ν Δ B z D) {ε C H : ℝ} (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hl : LatticeCenterTail ν Δ B z D)
    (hang : Inversion.Angular (referenceKernel ν Δ B z D) Δ)
    (hq : WardFlux.HasBoundaryLimit (referenceKernel ν Δ B z D) K Δ)
    (hsmall : WardSmallInsertion Δ (magneticInsertion K Δ B)) :
    IsLatticeStressTensor ν S z μ K Δ B (referenceKernel ν Δ B z D)
      (magneticInsertion K Δ B) D := by
  have hb := hv.basicValue hν hS h hD hε hf hs
    (spin_of_twist hν hS h ht) (wall_of_twist hν ht)
  exact hb.reference.lattice hν hS h ht hD hε hf hs hl
    (hb.tensor hν hS h hD hl hang hq hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
