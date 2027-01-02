module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Collar.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Metric
import Mathlib.Tactic.Linarith

/-! Measure the gap and location of an individual activated letter before adjoining it to the retained diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar

open Metric
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Letter.Period.Magnetic.Placement (Layout)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (double_length)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w : ℝ} {n : ℕ} (L : Layout F u w n)
    {i j : Fin n} (z : Space) {x y : Point 2} {p : Space}

set_option maxHeartbeats 900000


open Spherical.Mixed (Graph)
open Letter.Period.Magnetic

variable (hz : ‖z‖ = 1) {d : ℝ} {g : Graph}

def letterGraph (i : Fin n) (Y : Slot.Local F u) :=
  Graph.single z hz (Placement.place (L.center i) (L.scale i) Y.val)

theorem letter_support (hF : 1 ≤ F.protect) (i : Fin n) (Y : Slot.Local F u)
    (j : Fin (letterGraph L z hz i Y).word.1) :
    ‖((letterGraph L z hz i Y).word.2 j).center - L.center i‖ ≤ (L.scale i).val * u := by
  let t : Sphere := (L.center i,L.scale i)
  change ‖(Initial.Place.act t (Y.val.2 j)).center - L.center i‖ ≤ _
  rw [Initial.Place.center]
  change ‖(L.scale i).val • (Y.val.2 j).center + L.center i - L.center i‖ ≤ _
  rw [add_sub_cancel_right,norm_smul_of_nonneg (L.scale i).property.le]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hF)
      ((Y.val.2 j).last_pos F.ratio_ge).le)).trans (Y.property.2.2 j).le)
    (L.scale i).property.le

theorem letter_gap (hF : 1 ≤ F.protect) (hw : w ≤ 1) (i : Fin n) (Y : Slot.Local F u) :
    (letterGraph L z hz i Y).gap ((L.scale i).val/16) ≤ 32^3 * gaps Y.val.2 2 := by
  have hs : 0 < (L.scale i).val := (L.scale i).property
  refine Precision.Circuit.Prune.Origin.placed_gap z hz (L.center i,L.scale i) Y.val
    (fun j => placed_radius L hw (letter_support L z hz hF i Y j)) (by linarith only [hs])
    (by linarith only [L.small i]) ?_
  change 16*((L.scale i).val/16) ≤ (L.scale i).val
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar
end
