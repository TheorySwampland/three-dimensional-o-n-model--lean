module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Aim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! As the angular radius increases, the displacement of the
normalised centre is strictly smaller than the radial gain. This
holds along the whole path through the intermediate orientations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Aim

open Metric Set Real
open Refined.Latitude (belt widths widths_pos widths_sin sin_pos_belt cos_lower)
open Refined.Transverse (Circles)

variable {θ r s : ℝ} {p q : Aim}

theorem within (hp : p.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) :
    p.cut θ r ⊆ ball 0 2 := by
  rw [cut_eq hp ht hr]
  intro z hz
  have hf := factor_pos hp ht hr
  have hm := mul_le_mul (factor_le hp ht hr) (add_le_add p.w_le (sin_width hr))
    (add_nonneg (norm_nonneg _) (widths_sin hr).le) (by norm_num)
  have he := dist_triangle z (p.factor θ r • p.w) 0
  rw [dist_zero_right (p.factor θ r • p.w),norm_smul,Real.norm_of_nonneg hf.le] at he
  exact mem_ball.mpr (by linarith only [he,mem_ball.mp hz,hm])

theorem pair_geometry (hp : p.Safe) (hq : q.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) :
    IsOpen (p.pair q θ r) ∧ p.pair q θ r ⊆ ball 0 2 ∧ Circles (frontier (p.pair q θ r)) := by
  refine ⟨?_,union_subset (within hp ht hr) (within hq ht hr),?_⟩
  · rw [pair,cut_eq hp ht hr,cut_eq hq ht hr]
    exact isOpen_ball.union isOpen_ball
  rw [pair,cut_eq hp ht hr,cut_eq hq ht hr]
  exact (Circles.ball _ (mul_pos (factor_pos hp ht hr) (widths_sin hr))).frontier_union
    (Circles.ball _ (mul_pos (factor_pos hq ht hr) (widths_sin hr)))

private theorem rise (hr : r ∈ widths) (hs : s ∈ widths) (h : r < s) :
    8/5*(cos r-cos s) < sin s-sin r := by
  have hd := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (widths_pos hr).le
      (by linarith only [hs.2,pi_gt_three]) h)
  have he : 8/5 * (sin s + sin r) < cos r + cos s := by
    linarith only [sin_width hr,sin_width hs,cos_width hr,cos_width hs]
  apply lt_of_mul_lt_mul_right _ (add_nonneg (widths_sin hs).le (widths_sin hr).le)
  linarith only [mul_lt_mul_of_pos_left he hd,sin_sq_add_cos_sq r,sin_sq_add_cos_sq s]

private theorem movement (hp : p.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths)
    (h : r < s) : |p.factor θ r - p.factor θ s| ≤ p.factor θ s * (cos r-cos s) := by
  have hv : |p.v-cos θ| ≤ (cos s+cos θ)*(cos r+p.v) := by
    have hh := mul_le_mul_of_nonneg_right (show 84/100 ≤ cos s+cos θ by
      linarith only [cos_width hs,cos_lower ht]) (denom hp hr).le
    unfold Safe at hp
    rw [abs_le]
    constructor <;> linarith only [hp,hh,cos_width hr,cos_lower ht,(abs_le.mp (cos_bound ht)).2,p.v_le]
  have hd := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (widths_pos hr).le
      (by linarith only [hs.2,pi_gt_three]) h)
  have hk := denom hp hr
  have hl := denom hp hs
  have hn := sin_pos_belt ht
  have hq := Latitude.sum_pos ht hs
  have he : p.factor θ r - p.factor θ s = p.factor θ s * (cos r-cos s) *
      ((p.v-cos θ)/((cos s+cos θ)*(cos r+p.v))) := by
    unfold factor
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (mul_pos (factor_pos hp ht hs) hd),abs_div,
    abs_of_pos (mul_pos hq hk)]
  exact mul_le_of_le_one_right (mul_pos (factor_pos hp ht hs) hd).le
    ((div_le_one (mul_pos hq hk)).mpr hv)

theorem grow (hp : p.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (h : r < s) :
    closure (p.cut θ r) ⊆ p.cut θ s := by
  rw [cut_eq hp ht hr,cut_eq hp ht hs]
  intro z hz
  have hc := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  have ht' := dist_triangle z (p.factor θ r • p.w) (p.factor θ s • p.w)
  rw [dist_eq_norm (p.factor θ r • p.w),← sub_smul,norm_smul,Real.norm_eq_abs] at ht'
  have hm := movement hp ht hr hs h
  have hu := mul_le_of_le_one_right (abs_nonneg (p.factor θ r - p.factor θ s)) p.w_le
  have hv := mul_le_mul (le_abs_self _ |>.trans hm) (sin_width hr)
    (widths_sin hr).le ((abs_nonneg _).trans hm)
  have hh := mul_lt_mul_of_pos_left (rise hr hs h) (factor_pos hp ht hs)
  exact mem_ball.mpr (by linarith only [hc,ht',hu,hm,hv,hh,abs_nonneg (p.factor θ r - p.factor θ s)])

theorem pair_grow (hp : p.Safe) (hq : q.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths)
    (h : r < s) : closure (p.pair q θ r) ⊆ p.pair q θ s := by
  rw [pair,closure_union]
  exact union_subset_union (grow hp ht hr hs h) (grow hq ht hr hs h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Aim
