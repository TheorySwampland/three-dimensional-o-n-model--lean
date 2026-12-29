module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Pair.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Sphere

/-! # The conformal Ward identity of the joint family

The local law holds for magnetic words. Replacing the currents and the
stress tensors by magnetic pairs one at a time gives it for all words,
and hence the flux of the stress tensor through every separating sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling
open QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {T : Stress.Insertion}

/-- From primary covariance and the local law of the magnetic words to the
conformal Ward identity with arbitrary spectators. -/
theorem ward_of_magnetic (hs : IsSplit Δ Bj Bt P Q G)
    (hc : PrimaryCovariance G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform)
    (hb : ∀ n (m : Fin n → Fin 2), LocalLaw G Δ fun i => spin (m i)) :
    HasConformalWardIdentity G CurrentStressKernel.tensor
      (CurrentStressKernel.dimension fun _ => Δ) CurrentStressKernel.rotate :=
  ward_of_law hs.smooth (local_law hs hc hb)

/-- The conformal Ward identity of the joint family of a given magnetic limit. -/
theorem conformal_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hQ : Stress.IsConformalStressTensor μ K Δ Bt Q T) (hs : IsSplit Δ Bj Bt P Q G) :
    HasConformalWardIdentity G CurrentStressKernel.tensor
      (CurrentStressKernel.dimension fun _ => Δ) CurrentStressKernel.rotate :=
  ward_of_magnetic hs (covariance_of_stress hs hQ) (magnetic_law hν hS h hQ hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
