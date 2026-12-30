module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Posterior

/-! The signed law at every time is a substitution in the same
local word series. The detector fixes the argument at time zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open Layer.Word (profile)
open scoped Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D D' : Detector A X} {u : E →L[ℝ] ℝ}
    {P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ))}
variable (h : Kernel.Normalized (r.forward D') (r.posterior u) u B.mass (B.cylinders.operator D) P)

include h in
theorem readout (hu : u B.one = 1) (D₀ : Detector A X) (i : ℤ) :
    (reading X (B.cylinders.operator D₀)).compFormalMultilinearSeries (P i) =
      (r.forward D₀).comp (Kernel.variation P i) := by
  change (B.cylinders.operator D₀).compFormalMultilinearSeries (Kernel.functional P i) = _
  rw [posterior h hu,Orbit.observe_comp]
  rfl

include h in
theorem position (hu : u B.one = 1)
    (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) (i : ℤ) :
    (reading X (B.cylinders.operator D)).compFormalMultilinearSeries (P i) =
      Kernel.variation P i := by
  rw [readout h hu,hd]
  refine id_comp' _ _ 0 ?_
  rw [Kernel.variation,ContinuousLinearMap.compFormalMultilinearSeries_apply',h.centered,
    _root_.zero_apply,map_zero]

include h in
theorem start (hu : u B.one = 1) (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) :
    Kernel.variation P 0 = FormalMultilinearSeries.id ℝ X 0 :=
  (position h hu hd 0).symm.trans h.pin

include h in
theorem present (hu : u B.one = 1) (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) :
    Kernel.functional P 0 = r.terms := by
  rw [posterior h hu,start h hu hd,FormalMultilinearSeries.comp_id]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
