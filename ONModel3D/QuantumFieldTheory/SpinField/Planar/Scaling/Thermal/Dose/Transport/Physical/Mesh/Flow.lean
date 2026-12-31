module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Meter

/-! Recover thermal flow and the sampled transport estimates from
the same vanishing-packet criterion on the charged grids. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (Measured)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

theorem flow_of_charged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ChargedGrid hν hS hp Q) :
    ∃ n C, 0 < C ∧ Thermal.Dose.Transport.Flow ν n C :=
  Thermal.Dose.Recovery.of_eliminates (eliminates_of_charged hν hS hp hw h) hν hp
    (Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.recovers hν hS hp hw)

theorem samples_of_grids (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ChargedGrid hν hS hp Q) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Samples hν hS p Q M m :=
  samples_of_charged hν hS hp hw hQ (flow_of_charged hν hS hp hw h) (h Q hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
