module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension

/-! On the prescribed integer grid take the full invariant subspace
for the thermal tests. The special charge and the signed separation
then use precisely the same physical surface and closed subspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (Measured)
open Equator.Rigid.Special.Radial
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Dose.Transport.Physical.Mesh (at_log)
open Thermal.Exclusion.Detection.Physical.Plane (separation_of_time)
open Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux (physical_time)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

set_option maxHeartbeats 1200000 in
theorem charged_grids (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) :
    ∀ Q ∈ clusterLaws ν S p, ChargedGrid hν hS hp Q := by
  intro Q hQ N hr a ha hl hn he U W hu hW ρ hρ π Y c d g K
  let I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends) := ⊤
  have hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends)) := isClosed_univ
  have hc := (hw.primary hν hS hp hQ).2.2
  rw [Equator.Law.dimension_eq hν hS hp hQ K.scales] at hc
  refine ⟨I,hI,Forecast.charged_of_physical g c hn hW d I hI (log_ratio hr) K hc hr.pos,?_⟩
  intro k B hs
  exact separation_of_time c hν hS ha hl hn hu hW (log_top hr) he d I hI hp hw hr
    (at_log hr he) hs (physical_time hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
