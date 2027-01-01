module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Placement

/-! Realize the physical observation on every finite support using one scaled slot and the same exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Filter
open scoped Topology

variable {a : ℕ} (h : Room F u η γ)
    (ha : ∀ z ∈ X, (scale F a).val * (‖r • embed z‖ + v) ≤ u)

theorem capsule_image (w : Fiber F v r X) :
    (Support.slot ((capsule ha).assemble (fun _ => w))).val =
      Placement.place 0 (scale F a) w.val := by
  change Placement.stack ((capsule ha).family (fun _ => w)) = _
  rw [Support.stack_one]
  rfl

include h in
theorem realizes (hv : v < 1/2) (hO : Separation F v r X O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width)) :
    ∃ T : Space F v r X →L[ℝ] ℝ, Reading η o O T := by
  obtain ⟨a,hu⟩ := fits h X r v
  let V := Placement.place 0 (scale F a) O
  let L := probe h o V
  have ht : Tested L := ⟨_,fun _ => rfl⟩
  refine ⟨L.comp (compress h hu hv),tested_compress h hu hv ht,?_⟩
  intro w
  rw [ContinuousLinearMap.comp_apply,compressed]
  unfold L V
  rw [probe,Slot.pairing_point,F.put_slice,capsule_image,← Flow.Room.place_join]
  have hw := hO.join h.fit.one w
  exact (hi (0,scale F a) _ _ hw
    ⟨Placement.legal_place _ _ hw.1,Placement.tuned_place _ _ (Slot.scale_lattice F a) hw.2⟩
    (Initial.Place.nodes (0,scale F a) _).symm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
