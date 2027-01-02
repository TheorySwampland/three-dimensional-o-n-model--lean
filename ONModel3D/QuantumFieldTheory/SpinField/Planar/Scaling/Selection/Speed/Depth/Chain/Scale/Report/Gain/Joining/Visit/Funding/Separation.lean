module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Error
import Mathlib.Tactic.Linarith

/-! At fixed finite mesh the discrete spacing and the frame protection pay both nearest-point errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Network Network.Flow Filter Critical
open Network.Flow.Slot (scale)
open Acceleration.Menu (Size location bend rounded nearest_error)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r : ℝ} {j i m : ℕ}

theorem clearance_at (h : Fit F) (b : Size F r j i)
    (hu : ∃ k, F.ends.unit.val = (scale F k).val) (hm : 8 ≤ m)
    (hw : r / width m ≤ (scale F i).val) :
    ∀ a, clearance F r m j i (F.ends.inner a) := by
  intro a x y hxy
  let p := F.ends.inner a
  have hd : 4 * (scale F i).val ≤
      ‖(scale F j).val • p.point x - (scale F j).val • p.point y‖ := by
    have hp : 4 * F.ends.unit.val ≤ ‖p.point x - p.point y‖ := by
      have he : 2 * (F.protect * F.ends.unit.val) <
          QFTInfra.Foundation.radius (p.point x - p.point y) := h.inner a x y hxy
      have h₂ : (4:ℝ) ≤ F.protect := (by norm_num : (4:ℝ) ≤ 4096).trans h.protect
      refine (mul_le_mul_of_nonneg_right h₂ F.ends.unit.property.le).trans ?_
      exact le_of_mul_le_mul_left (he.le.trans (Current.Multiple.radius_le_norm _))
        (by norm_num : (0:ℝ) < 2)
    rw [← smul_sub,norm_smul_of_nonneg (scale F j).property.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (scale F j).property.le)
    rw [mul_left_comm (scale F j).val]
    exact mul_le_mul_of_nonneg_left (discrete h b hu) (by norm_num)
  let u := location r (scale F j).val m (p.point x)
  let v := location r (scale F j).val m (p.point y)
  have hx : ‖(scale F j).val • p.point x - u‖ ≤ (scale F i).val :=
    (location_error b hm (h.low a x)).trans hw
  have hy : ‖(scale F j).val • p.point y - v‖ ≤ (scale F i).val :=
    (location_error b hm (h.low a y)).trans hw
  have t₁ := dist_triangle ((scale F j).val • p.point x) u ((scale F j).val • p.point y)
  have t₂ := dist_triangle u v ((scale F j).val • p.point y)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at t₁
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev v] at t₂
  change 2 * (scale F i).val ≤ ‖u-v‖
  linarith only [hd,hx,hy,t₁,t₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
