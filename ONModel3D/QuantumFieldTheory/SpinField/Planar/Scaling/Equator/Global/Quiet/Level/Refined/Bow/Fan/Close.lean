module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the distance between a supporting centre and
the midpoint of a reference diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric

variable {θ d r b u v t h : ℝ}

theorem post_dist (h : Data θ d r) (u v : ℝ) :
    dist (post θ d u r) (post θ d v r) ≤ offset θ d r * (2*|u-v|) := by
  rw [post,post,dist_smul₀,Real.norm_of_nonneg h.offset_bounds.1.le]
  exact mul_le_mul_of_nonneg_left (unit_le ..) h.offset_bounds.1.le

theorem front_distance (hr : Data θ d r) (b t : ℝ) :
    |front θ d b t r - size θ d r - offset θ d r| ≤ offset θ d r*(2*|t|) := by
  have hi := abs_dist_sub_le (post θ d b r) (post θ d (b+t) r)
    (point θ d (b+t) b r)
  rw [dist_comm (post θ d b r),dist_comm (post θ d (b+t) r),hr.ray,
    point,post,dist_line,abs_of_nonneg (show 0 ≤ exit θ d (b+t) b r - offset θ d r by
      linarith only [(hr.ray_bounds (b+t) b).1,hr.offset_bounds.2])] at hi
  have hu := post_dist hr b (b+t)
  rw [show b-(b+t) = -t by ring,abs_neg] at hu
  rw [sub_right_comm]
  exact hi.trans hu

theorem back_distance (hr : Data θ d r) (b t : ℝ) :
    |back θ d b t r - size θ d r + offset θ d r| ≤ offset θ d r*(2*|t|) := by
  have hi := abs_dist_sub_le (post θ d b r) (post θ d (b+t) r)
    (point θ d (b+t) (b+π) r)
  rw [dist_comm (post θ d b r),dist_comm (post θ d (b+t) r),hr.ray,point,
    unit_half,smul_neg,← neg_smul,post,dist_line,abs_of_nonpos (show -exit θ d (b+t) (b+π) r - offset θ d r ≤ 0 by
      linarith only [hr.exit_pos (b+t) (b+π),hr.offset_bounds.1])] at hi
  have hu := post_dist hr b (b+t)
  rw [show b-(b+t) = -t by ring,abs_neg] at hu
  simp only [neg_sub,sub_neg_eq_add] at hi
  unfold back
  convert hi.trans hu using 1
  congr 1
  ring

theorem close_line (hr : Data θ d r) (_hh : 0 < h) (hd : d*u ≤ 4*h)
    {a c : ℝ} (ha : |a| ≤ u) (hc : |c| ≤ u) (hv : v ∈ band b u) :
    dist (post θ d v r) ((line b (front θ d b a) (back θ d b c)).center r) ≤ 100*h := by
  have he (w : ℝ) (hw : |w| ≤ u) : offset θ d r * (2*|w|) ≤ 8*h := by
    linarith only [hd,mul_le_mul hr.gap.2 hw (abs_nonneg _) hr.turn.1.le]
  refine (dist_triangle _ (post θ d b r) _).trans ?_
  have hx := (post_dist hr v b).trans (he _ (abs_le.mpr
    ⟨by linarith only [hv.1],by linarith only [hv.2]⟩))
  have hp := abs_le.mp ((front_distance hr b a).trans (he a ha))
  have hq := abs_le.mp ((back_distance hr b c).trans (he c hc))
  apply add_le_of_le_sub_right
  apply hx.trans
  rw [le_sub_comm]
  dsimp only [line,post]
  rw [dist_line,abs_le]
  constructor <;> linarith only [hp,hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
