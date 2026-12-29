module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time

/-! The physical vacuum and time evolution satisfy the abstract clock laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Light.Index} {t : ℕ → ℝ}

theorem time_clock (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) : Clock (Light.Plane.time hν hv ht) (Light.Plane.origin hν hv ht) where
  unit := Light.Plane.origin_norm hν hv ht
  zero := Light.Plane.time_zero hν hv ht
  add := Light.Plane.time_add hν hv ht
  adjoint := Light.Plane.time_star hν hv ht
  fixed := Light.Plane.time_origin hν hv ht
  bound := Light.Plane.time_norm hν hv ht
  strong := Light.Plane.time_continuous hν hv ht
  orbit x := ((Lower.Surface.clockAxis hν hv ht).upper x).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
