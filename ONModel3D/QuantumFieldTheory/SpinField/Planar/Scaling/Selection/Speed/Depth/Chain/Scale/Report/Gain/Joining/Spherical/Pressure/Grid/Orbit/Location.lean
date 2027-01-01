module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Low

/-! The reflection sends a supported contribution to its reflected support
and preserves the spatial weight when its reference point is reflected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
open Spherical.Projection

theorem spatial_weight (τ r : ℝ) (z : Atlas.Space) (v : Body n ha (Spherical.Projection.Carrier.Common E)) :
    Terms.weight n ha (Spherical.Projection.Carrier.Common E) τ r z ((spatial n ha E).isometry v) =
      (spatial n ha E).isometry (Terms.weight n ha (Spherical.Projection.Carrier.Common E) τ r (Atlas.flip z) v) :=
  (spatial n ha E).change_apply (Orientation.rate_eq n τ r z) v

theorem spatial_put {i : Finset (Cell n)} (hi : i ∈ active n A ha) (z : Spherical.Projection.Carrier.Common E) :
    (spatial n ha E).isometry (put ha i z) =
      put ha (mirror i) (Reflected.change Reflected.action z) := by
  refine (canvas n ha).equal ℝ (fun _ => Spherical.Projection.Carrier.Common E) fun j hj => ?_
  change Record.coordinate j ((spatial n ha E).isometry (put ha i z)) = _
  rw [spatial_at _ hj]
  by_cases he : j = mirror i
  · subst j
    rw [mirror_twice]
    have hh : Record.coordinate i (put ha i z) = z :=
      (canvas n ha).at_inject ℝ (fun _ => Spherical.Projection.Carrier.Common E) i hi z
    rw [hh,put,Canvas.at_inject _ _ _ _ (mirror_live hi)]
  have hk : mirror j ≠ i := fun h => he ((mirror_twice j).symm.trans (congrArg mirror h))
  have hh : Record.coordinate (mirror j) (put ha i z) = 0 :=
    (canvas n ha).at_other ℝ (fun _ => Spherical.Projection.Carrier.Common E) hk z
  rw [hh,map_zero,put,Canvas.at_other _ _ _ he]

theorem spatial_commute (f : Spherical.Projection.Carrier.Common E →L[ℝ] Spherical.Projection.Carrier.Common E)
    (h : ∀ x, Reflected.change Reflected.action (f x) = f (Reflected.change Reflected.action x))
    (v : Body n ha (Spherical.Projection.Carrier.Common E)) :
    let F := (canvas n ha).act ℝ ℝ (fun _ => f)
    (spatial n ha E).isometry (F v) = F ((spatial n ha E).isometry v) := by
  let F' := (canvas n ha).act ℝ ℝ (fun _ => f)
  have he (j) (hj : j ∈ active n A ha) (y : Body n ha (Spherical.Projection.Carrier.Common E)) :
      Record.coordinate j (F' y) = f (Record.coordinate j y) :=
    (canvas n ha).read_act ℝ ℝ (fun _ => f) y j hj
  refine (canvas n ha).equal ℝ (fun _ => Spherical.Projection.Carrier.Common E) fun j hj => ?_
  change Record.coordinate j ((spatial n ha E).isometry (F' v)) =
    Record.coordinate j (F' ((spatial n ha E).isometry v))
  rw [spatial_at _ hj,he _ (mirror_live hj),he _ hj,spatial_at _ hj,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
