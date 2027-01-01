module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Lone

/-! The input-side operation on one original support is the real centered graph, in its physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)
variable {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Terms
variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable {i : Finset (Cell (n*b))}

def centered (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (i : Finset (Cell (n*b))) :=
  scale b p k i.card (m.take i - (m.read i).smulRight m.empty)

theorem direct_value (hi : i ∈ active (n*b) A ha) (v : Body (n*b) ha (Common E)) :
    q.value x y m he v {.inl i} =
      w.aloneOp i (centered m i (Record.coordinate i v)) := by
  let z := fun j : ↥({.inl i} : Cluster (n*b)) => (x.axis m he).image v j.val
  have ha' := Cost.Axis.accepted (g := x.layer) (i := i) hi
  change (if admitted x.layer.G x.layer.S {.inl i} then
    direct w {.inl i} z else 0) = _
  rw [ite_eq_left ha',direct,dite_eq_left (lone hi),w.dispatch_single]
  rfl

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
