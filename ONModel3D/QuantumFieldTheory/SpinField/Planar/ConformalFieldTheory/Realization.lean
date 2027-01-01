module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Singleton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Joint

/-! Keep the lattice data and the magnetic reconstruction fixed when
constructing the stress tensor and the angular current. Each measurement
uses the same magnetic kernels and the same exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

structure Realization where
  positive : 0 < betaChi
  ν : ProbabilityMeasure (SpinConfiguration 2)
  S : LatticeFamily
  free : IsFreeBoundaryState betaChi ν
  raw : IsRawField S
  z : Spacing → Spacing
  μ : FieldLaw 2
  M : MomentFamily 2
  W : JointDistribution 2 (Fin 2)
  K : Kernel 2
  Δ : ℝ
  limit : Planar.Joint.Limit ν S z μ M W K Δ
  classification : Planar.Joint.Classification ν S z μ W Δ
  stress : ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Stress.Insertion)
    (D : Stress.Fixed.Calibration) (l : Stress.Fixed.Part → ℝ),
    Stress.Fixed.Construction.IsLatticeStressTensor ν S z μ K Δ B G T D ∧
    Stress.Fixed.Construction.HasConstantNormalization ν S z Δ B G T D l
  current : ∃ (C B : ℝ) (G : Current.Mixed) (L : Current.Insertion),
    Current.Lattice.IsLatticeCurrent ν S z μ K Δ C G L ∧
    Current.Lattice.SpinPairMeasurement ν K Δ C B G

theorem realized_of_probe {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {p : RealTest} (hp : p ≠ 0) (hs : ∃ η, clusterLaws ν S p = {η}) :
    Nonempty Realization := by
  obtain ⟨z,μ,M,W,K,Δ,hc,hu⟩ := (magnetic_iff_singleton hν hS hp).mpr hs
  have h := Planar.Joint.Limit.of_legacy hc
  exact ⟨⟨raw_input.1,ν,S,hν,hS,z,μ,M,W,K,Δ,h,Planar.Joint.Classification.of_legacy hu,
    Stress.Fixed.Construction.exists_constant_normalization_of_joint ν S hν hS z μ M W K Δ h,
    Current.Lattice.exists_lattice_current_of_joint ν S hν hS z μ M W K Δ h⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
end
