module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Collar.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Collar.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An insertion outside a letter zone stays a positive distance beyond the projected terminal scale of each of its actual nodes. -/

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

variable (hz : ‖z‖ = 1)


open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated)
variable {G : Frame κ} (M : Model G)
    (hr : G.ratio.val = F.ratio.val)
    (hM : 8*M.guard ≤ F.protect)
    (hv : u < v)

theorem guarded_item (i : Fin n) (Y : Slot.Local F u)
    (j : Fin (letterGraph L z hz i Y).word.1) :
    let b := (letterGraph L z hz i Y).word.2 j
    ‖b.center-L.center i‖ + F.protect*b.last F.ratio.val < (L.scale i).val*u := by
  let q : Sphere := (L.center i,L.scale i)
  change ‖(Initial.Place.act q (Y.val.2 j)).center - L.center i‖ +
      F.protect*(Initial.Place.act q (Y.val.2 j)).last F.ratio.val < _
  rw [Initial.Place.center,Initial.Place.last]
  change ‖(L.scale i).val • (Y.val.2 j).center + L.center i - L.center i‖ +
    F.protect*((L.scale i).val*(Y.val.2 j).last F.ratio.val) < _
  rw [add_sub_cancel_right,norm_smul_of_nonneg (L.scale i).property.le,
    mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left (Y.property.2.2 j) (L.scale i).property

include hr hM in
theorem guarded_outside (hp : p ∉ patchAt L z v i)
    (Y : Slot.Local F u) (j : Fin (letterGraph L z hz i Y).word.1) :
    let b := letterGraph L z hz i Y
    2*(width u v * (L.scale i).val) + 2*(M.guard*b.finalScale G.ratio.val j) <
      dist p (b.point j) := by
  let b := (letterGraph L z hz i Y).word.2 j
  have hG := zero_lt_one.trans_le M.guard_pos
  have hF : 1 ≤ F.protect := by linarith only [M.guard_pos,hM]
  have hh := patch_margin L z hp (letter_support L z hz hF i Y j)
  have he := guarded_item L z hz i Y j
  have hb := (b.last_pos F.ratio_ge).le
  have hd := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hb (unit_le b.center)) hG.le
  change 2*(width u v * (L.scale i).val) +
    2*(M.guard*(unit b.center * b.last G.ratio.val)) < dist p (chart z b.center)
  rw [hr,width]
  change ‖b.center-L.center i‖ + F.protect*b.last F.ratio.val < _ at he
  change (v*(L.scale i).val-‖b.center-L.center i‖)/4 ≤ dist p (chart z b.center) at hh
  linarith only [hh,he,hd,mul_le_mul_of_nonneg_right hM hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar
end
