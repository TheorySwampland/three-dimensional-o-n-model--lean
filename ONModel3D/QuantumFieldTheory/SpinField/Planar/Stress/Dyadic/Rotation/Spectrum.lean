module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Result

/-! # The uniform complex-angle cutoff on the original planar lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L : Layer ν t H}
    {R : ℝ} {j k : Fin 3}


theorem Joint.axial (J : Joint L K) (hν : IsFreeBoundaryState betaChi ν)
    (hi : j ≠ t) : J.Axial j :=
  Cone.Axial.bound J hi (Cone.Diagonal.axial_summable hν hi)
    (Cone.Diagonal.axial_slices hν hi)

/-- The cutoff constant is three in every ordered coordinate frame. -/
theorem hasCut (hν : IsFreeBoundaryState betaChi ν) (hR : 1 ≤ R) : HasCut ν R := by
  apply hasCut_of_axial hν hR
  intro t j htj K _ _ _ _ _ J
  exact J.axial hν htj.symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
