module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Send
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reprice

/-! Changing the common pressure scale commutes exactly with the transport of every measured high row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Projection.Registration (Model)
open Slot (Mass Local point)
open Pressure.Convolution (reprice reprice_raw reprice_pull)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b s : ℝ} {M : Projection.Registration.Model F} {θ η : Wide}

open Pressure.Convolution (lift project reprice_twice)
namespace Priced

theorem lift_send (h : Priced l θ G b M) (hs : 0 < s) (r : ℝ) (x : Mass G b) :
    lift M hs r (h.send s x) = project M r (h.send r x) := by
  change project M r (reprice M hs r (reprice M zero_lt_two s (h.transport x))) = _
  rw [reprice_twice]
  rfl

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
