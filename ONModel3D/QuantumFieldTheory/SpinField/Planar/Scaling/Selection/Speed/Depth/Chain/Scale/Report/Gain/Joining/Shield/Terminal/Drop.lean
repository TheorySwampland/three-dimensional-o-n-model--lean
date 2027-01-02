module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Single

/-! Appending the unit graph does not change the physical reader, including on signed measures with no atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000

namespace RoomFor

variable (h : RoomFor r u v w X Y Z) (η : Wide)
    (T : Space F w r Z →L[ℝ] ℝ)

def restrictLeft : Space F u r X →L[ℝ] ℝ :=
  (T.comp (h.fuse η)).comp (N.product.flip (Support.point η (Support.unit F v r Y)))

theorem restrict_left (ht : Reading η o O T) : Reading η o O (h.restrictLeft η T) := by
  refine ⟨Parent.tested_left (h.tested η ht.tested) _,?_⟩
  intro a
  change T (h.glue η (Support.point η a) (Support.point η (Support.unit F v r Y))) = _
  rw [h.point,ht.point]
  exact congrArg (fun p => Flow.value F.cost F.period_pos o η.width (Flow.join O p))
    (Seed.Append.join_unit _)

theorem drop {P : Space F u r X →L[ℝ] ℝ} (ht : Reading η o O T)
    (hp : Reading η o O P) (a : Space F u r X) :
    T (h.glue η a (Support.point η (Support.unit F v r Y))) = P a := by
  have hs := h.restrict_left η T ht
  exact congrFun (Parent.on_points η hs.tested hp.tested
    (fun x => (hs.point x).trans (hp.point x).symm)) a

end RoomFor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
