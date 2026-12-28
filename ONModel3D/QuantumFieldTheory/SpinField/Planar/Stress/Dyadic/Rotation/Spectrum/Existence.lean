module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut

/-! # A common low-energy lattice cutoff in each ordered coordinate frame -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


def HasCut (ν : Grid.Law) (R : ℝ) : Prop :=
  ∀ t j k : Fin 3, t ≠ j → t ≠ k → j ≠ k →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (L : Layer ν t H) (D : Cone.Modes K 3 R) (π : Cone.Rep K H), Cut L j k D π

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
