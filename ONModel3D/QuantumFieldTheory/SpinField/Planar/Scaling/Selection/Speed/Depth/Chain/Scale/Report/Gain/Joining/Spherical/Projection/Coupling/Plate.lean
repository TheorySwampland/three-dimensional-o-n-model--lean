module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Lookup

/-! Comparison of the actual coordinate with the regularized
coordinate used to prove the local estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mark (negative)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Projection.Carrier (enter leave)

variable (S : low Q Δ p →L[ℝ] Mass X.F u)
    (a : Patch.Outlet M K τ H s n) (i : Cell n)

def plate : N Graph →L[ℝ] U :=
  (Stream.coordinate X.m).comp (a.read (Orientation.choose i))

def slide : W →L[ℝ] W := (enter X.m.S (plate X a i)).comp (toFace S (lookup X a) i)

def recover : W →L[ℝ] W := (fromFace S (lookup X a) i).comp (leave X.m.S (plate X a i))

theorem slide_read (hS : ∀ z, X.m.Q (S z) = z) (y : W) :
    X.m.Q (slide X S a i y).1.1 = X.m.Q y.1.1 := by
  change Carrier.coordinate X.m.Q (enter X.m.S (plate X a i)
    (toFace S (lookup X a) i y)) = _
  rw [Carrier.entered _ _ _ X.m.project_S]
  change X.m.Q (leave S (lookup X a {i}) y).1.1 +
    Stream.coordinate X.m (a.read (Orientation.choose i) (Reflected.side i y.2)) = _
  rw [← lookup_single]
  exact Carrier.cancel X.m.Q S _ hS y

theorem orient_pure (y : E) : orient i (Carrier.pure y) = Carrier.pure y := by
  change ((y,Reflected.side i 0),Reflected.side i 0) = ((y,(0:N Graph)),(0:N Graph))
  rw [map_zero]

theorem slide_pure (y : E) : slide X S a i (Carrier.pure y) = Carrier.pure y := by
  rw [slide,ContinuousLinearMap.comp_apply,toFace,ContinuousLinearMap.comp_apply,
    Carrier.leave_pure,orient_pure,Carrier.enter_pure]

theorem recover_zero (z : E) (g : N Graph) :
    recover X S a i ((z,g),0) = orient i ((z,g),0) := by
  change ((z + -(X.m.S (plate X a i 0)) + S (lookup X a {i} (Reflected.side i 0)),
    Reflected.side i g),Reflected.side i 0) = ((z,Reflected.side i g),Reflected.side i 0)
  rw [map_zero,map_zero,map_zero,map_zero,map_zero,neg_zero,add_zero,add_zero]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
