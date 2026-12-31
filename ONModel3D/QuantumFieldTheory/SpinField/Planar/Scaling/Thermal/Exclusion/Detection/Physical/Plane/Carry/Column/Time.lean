module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardTime

/-! The physical column supplies the time law for every schedule. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Equator.Rigid.Special.Radial
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem positive_time (hν : IsFreeBoundaryState betaChi ν) : PositiveTime hν := by
  intro U t g ρ hρ π Y c hn W hW d I hI N hN K hc hpos r b A X hb hr hA hx D R hd hR z
  rw [show (![] : Fin 0 → Mark) = Fin.elim0 from Subsingleton.elim ..,
    show (![] : Config 2 0) = 0 from Subsingleton.elim ..]
  exact Forecast.time_of_physical g c hn hW d I hI hN K hc hpos hb hr hA hx D R hd hR z

theorem physical_time (hν : IsFreeBoundaryState betaChi ν) : PhysicalTime hν :=
  physical_time_of_positive (positive_time hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux
end
