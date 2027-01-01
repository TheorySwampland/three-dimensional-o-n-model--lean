module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rooms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Pixel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! Express the full raw radius in the actual terminal mesh. Every point in
a central sensor tile lies strictly inside the enlarged Euclidean box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index mem_tile tile)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem width_combine combine_assoc)
open Translation.Placement (ancestor ancestor_child pixelMesh)
open Planar.Recovery (location)
open scoped Classical Topology

namespace Reading

variable {m L s k n : ℕ} {z x : Site}

theorem anchored : ancestor m k z ∈ box n ↔ z ∈ box (reach m k n) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [ancestor,Layout.reach_succ,← index_iff,ih]

theorem combined (m L s k n : ℕ) :
    combine (reach m k n) (Chain.radius m L s) =
      combine n (Chain.radius m L (s+k)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [reach,ih,combine_assoc,Nat.add_succ,Chain.radius]

private theorem near {r : ℕ} (hx : x ∈ box (combine n r)) :
    ‖location (Meet.Restart.mesh r) x‖ < (n:ℝ)+1 := by
  have he : ‖location (Meet.Restart.mesh r) x‖ = (width r:ℝ)⁻¹ * ‖x‖ :=
    norm_sample_site _ _
  rw [he,inv_mul_lt_iff₀ (Nat.cast_pos.mpr (width_pos r))]
  refine (mem_box_norm.mp hx).trans_lt ?_
  unfold combine width
  push_cast
  nlinarith

theorem center_point (ha : ancestor m (k+2) z ∈ box n)
    (hx : x ∈ tile 0 (Chain.radius m L s) z) :
    ‖location (pixelMesh m (Meet.Restart.mesh (Chain.radius m L (s+(k+1))))) x‖ < (n:ℝ)+1 := by
  have he : x ∈ box (combine (reach m (k+2) n) (Chain.radius m L s)) := by
    rw [← index_iff,mem_tile.mp hx]
    exact anchored.mp ha
  rw [combined] at he
  have hm : pixelMesh m (Meet.Restart.mesh (Chain.radius m L (s+(k+1)))) =
      Meet.Restart.mesh (Chain.radius m L (s+(k+2))) := by
    apply Subtype.ext
    change (width m:ℝ)⁻¹ * (width (Chain.radius m L (s+(k+1))):ℝ)⁻¹ =
      (width (Chain.radius m L (s+(k+1)+1)):ℝ)⁻¹
    rw [Chain.radius,width_combine,Nat.cast_mul,mul_inv_rev]
  rw [hm]
  exact near he

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
