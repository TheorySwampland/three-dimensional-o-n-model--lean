module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Diagonal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Spectrum.Layer

/-! The spectral cutoff between energy and momentum in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Spectrum

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Spectrum

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

/-- It suffices to prove the scalar spectral inequality in one
transverse direction at a time, on the actual lattice layer. -/
theorem hasCut_of_axial {ν : Grid.Law} {R : ℝ} (hν : Row β ν)
    (hR : 1 ≤ R)
    (h : ∀ t j : Fin 3, t ≠ j →
      ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
        [MeasurableSpace K] [BorelSpace K] (J : Joint (Lattice.layer hν t) K), J.Axial j) :
    HasCut ν R := by
  intro t j k htj htk hjk
  let L := Lattice.layer hν t
  obtain ⟨K, _, _, _, _, _, ⟨J⟩⟩ := L.exists_joint
  have hj := h t j htj J
  have hk := h t k htk J
  exact ⟨Lattice.Space hν t, inferInstance, inferInstance, inferInstance,
    J.band R, inferInstance, inferInstance, L, J.modes hR hj hk, J.repLow R,
    J.cut htj htk hjk hR hj hk⟩

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L : Layer ν t H}
    {R : ℝ} {j k : Fin 3}

theorem Joint.axial (J : Joint L K) (hν : Row β ν)
    (hi : j ≠ t) : J.Axial j :=
  Cone.Axial.bound J hi (Cone.Diagonal.axial_summable hν hi)
    (Cone.Diagonal.axial_slices hν hi)

/-- The cutoff constant is three in every ordered coordinate frame. -/
theorem hasCut (hν : Row β ν) (hR : 1 ≤ R) : HasCut ν R := by
  apply hasCut_of_axial hν hR
  intro t j htj K _ _ _ _ _ J
  exact (Joint.axial J) hν htj.symm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Spectrum
end
