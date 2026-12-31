module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Thermal

/-! The thermal input and the sampled height estimates on a
cluster law use one family of physical grids. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (Measured)

theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    Uniqueness.ThermalInput ν S p hS ∧
      ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Samples hν hS p Q M m := by
  have hg := charged_grids hν hS hp hw
  exact ⟨thermal_of_charged hν hS hp hw hg,samples_of_grids hν hS hp hw hg hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
