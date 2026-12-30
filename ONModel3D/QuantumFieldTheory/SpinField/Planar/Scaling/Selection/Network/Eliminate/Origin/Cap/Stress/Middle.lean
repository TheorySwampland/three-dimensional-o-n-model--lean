module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Traverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Radius.Sealed

/-! The intermediate wall bound and the corresponding event estimate.
Dilation invariance allows the radius to be chosen after the law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Equator.Rigid (Measured axialUnit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}

open Selection.Speed.Depth.Pinned (Sealed)

theorem middle (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F)
    (hp : p ≠ 0) (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), Middle ν F p Q R C := by
  obtain ⟨L,hL,M,hM,hT⟩ := travels hν hF hp hw Q hQ
  exact middle_of_travels hν hF hp hw hQ hL hM hT

theorem sealed (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F)
    (hp : p ≠ 0) (hw : Measured ν F p) : Sealed ν :=
  sealed_of_travels hν hF hp hw (travels hν hF hp hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
