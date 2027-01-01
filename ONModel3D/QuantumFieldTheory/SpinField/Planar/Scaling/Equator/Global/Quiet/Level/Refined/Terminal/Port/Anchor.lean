module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Area.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Inverse
import Mathlib.Tactic.Linarith

/-! Control the physical anchor of each tip on the full radial interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

def Visible (d : ℝ) := ∀ r ∈ widths, ∀ j : ℝ, j^2 = 1 → -(3/5:ℝ) ≤ cos (d+j*r)

theorem visible_belt (h : d ∈ belt) : Visible d :=
  fun _ hr _ hj => (abs_le.mp (Tip.seam_bounds hj h hr).1).1

theorem visible_pole (h : |d| ≤ 1/100) : Visible d := by
  intro r hr j hj
  have ht := (abs_cos_sub_cos_le (d+j*r) (j*r)).trans (by rwa [add_sub_cancel_right] :
    |d+j*r-j*r| ≤ 1/100)
  rw [Tip.signed_cos hj] at ht
  linarith only [(abs_le.mp ht).1,(Tip.radius_bounds hr).2.2]

def anchor (d s j r : ℝ) := Stack.Guide.drop (axis (d+j*r) s)

theorem recover (h : Visible d) (hj : j^2 = 1) (hr : r ∈ widths) (s : ℝ) :
    stereo (anchor d s j r) = axis (d+j*r) s :=
  Stack.Guide.onto (axis_norm ..) (show -1 < cos (d+j*r) by linarith only [h r hr j hj])

theorem control (h : Visible d) (hj : j^2 = 1) (hr : r ∈ widths) (s : ℝ) :
    ‖anchor d s j r‖ ≤ 6 := by
  apply le_of_lt
  apply stereo_bound (x := axis (d+j*r) s)
  · change -(3/4:ℝ) ≤ cos (d+j*r)
    linarith only [h r hr j hj]
  rw [recover h hj hr,sub_self,norm_zero]
  norm_num

theorem motion (h : Visible d) (hj : j^2 = 1) (hr : r ∈ widths) (ht : t ∈ widths)
    (s : ℝ) : dist (anchor d s j r) (anchor d s j t) ≤ 10*|r-t| := by
  refine (Area.distance (control h hj hr s) (control h hj ht s)).trans ?_
  rw [recover h hj hr,recover h hj ht]
  refine mul_le_mul_of_nonneg_left ((chord_le ..).trans ?_) (by norm_num)
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  rcases sq_eq_one_iff.mp hj with hv|hv <;> simp [hv]

theorem localized (h : Visible d) (hj : j^2 = 1) (hr : r ∈ widths)
    (hw : w ∈ tiny) (hz : ‖stereo z - axis (d+j*r) s‖ ≤ 10*w) :
    z ∈ closedBall (anchor d s j r) (100*w) := by
  have hn := stereo_bound (x := axis (d+j*r) s) (z := z)
    (show -(3/4:ℝ) ≤ cos (d+j*r) by linarith only [h r hr j hj])
    (by linarith only [hz,hw.2])
  refine mem_closedBall.mpr ((Area.distance hn.le (control h hj hr s)).trans ?_)
  rw [recover h hj hr]
  linarith only [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
