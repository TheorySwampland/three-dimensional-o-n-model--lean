module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Result

/-! The same charged grids provide the flow for the thermal base and
the packet elimination used by the endpoint estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian MeasureTheory
open Equator.Rigid (Measured)
open Thermal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem thermal_of_charged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p)
    (h : ∀ Q ∈ clusterLaws ν S p, ChargedGrid hν hS hp Q) :
    Uniqueness.ThermalInput ν S p hS := by
  have b : Heated.Insertion.Base ν S hS p :=
    ⟨hν,hp,hw,flow_of_charged hν hS hp hw h⟩
  exact Reheat.input b (Heated.Rigid.relative b (eliminates_of_charged hν hS hp hw h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
