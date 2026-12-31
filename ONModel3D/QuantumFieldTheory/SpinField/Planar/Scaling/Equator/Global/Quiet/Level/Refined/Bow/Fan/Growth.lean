module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative nesting estimate. The motion of a centre is
smaller than the radial gain, uniformly in its longitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (widths widths_pos sin_pos_belt)
open Congruence (Aim)

variable {θ d r s : ℝ}

theorem sine_rise (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    2/5*(s-r) ≤ sin s - sin r := by
  have hi : (s+r)/2 ∈ widths :=
    ⟨by linarith only [hr.1,hs.1],by linarith only [hr.2,hs.2]⟩
  have hd : (s-r)/2 ∈ Icc (0:ℝ) (π/2) :=
    ⟨(half_pos (sub_pos.mpr he)).le,by linarith only [hr.1,hs.2,pi_gt_three]⟩
  have hk := mul_le_mul (Aim.cos_width hi) (sin_lower hd)
    (by linarith only [he]) (by linarith only [Aim.cos_width hi])
  rw [sin_sub_sin]
  linarith only [hk,he]

theorem cosine_drop (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    cos r-cos s ≤ 2/3*(sin s-sin r) := by
  have hp := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (widths_pos hr).le
    (by linarith only [hs.2,pi_gt_three]) he)
  have hu := mul_le_mul_of_nonneg_left (add_le_add (Aim.cos_width hr) (Aim.cos_width hs)) hp.le
  have hv := mul_le_mul_of_nonneg_left (add_le_add (Aim.sin_width hr) (Aim.sin_width hs))
    (show 0 ≤ sin s-sin r by linarith only [he,sine_rise hr hs he])
  linarith only [hp,hu,hv,sin_sq_add_cos_sq r,sin_sq_add_cos_sq s]

namespace Data

theorem shrink (h : Data θ d r) (k : Data θ d s) (he : r < s) :
    scale θ d r - scale θ d s ∈ Icc 0 (scale θ d s * (cos r-cos s)) := by
  have hp := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (widths_pos h.radius).le
    (by linarith only [k.radius.2,pi_gt_three]) he)
  have hn := sin_pos_belt h.base
  have hu := Latitude.sum_pos h.base k.radius
  have hk := h.valid
  have hl := k.valid
  have hid : scale θ d r - scale θ d s = scale θ d s * (cos r-cos s) *
      ((cos d-cos θ)/((cos s+cos θ)*(cos r+cos d))) := by
    unfold scale
    field_simp
    ring
  rw [hid]
  have hy := mul_pos (show 0 < scale θ d s by linarith only [k.factor.1]) hp
  have ht := abs_le.mp (Aim.cos_bound h.base)
  constructor
  · exact mul_nonneg hy.le (div_nonneg (by linarith only [ht.2,h.cosine]) (mul_pos hu hk).le)
  apply mul_le_of_le_one_right hy.le
  rw [div_le_one (mul_pos hu hk)]
  linarith only [ht.1,cos_le_one d,mul_le_mul (show 84/100 ≤ cos s + cos θ by
    linarith only [ht.1,Aim.cos_width k.radius]) (show 185/100 ≤ cos r + cos d by
    linarith only [h.cosine,Aim.cos_width h.radius]) (by norm_num) hu.le]

theorem small_movement (h : Data θ d r) (k : Data θ d s) (he : r < s) :
    offset θ d r - offset θ d s ∈ Icc 0 ((s-r)/1000) := by
  have hp := h.shrink k he
  have ht : cos r-cos s ≤ s-r :=
    (le_abs_self _).trans ((abs_cos_sub_cos_le r s).trans_eq (abs_of_neg (sub_neg.mpr he) |>.trans
      (neg_sub _ _)))
  have hl := mul_le_mul_of_nonneg_left ht (show 0 ≤ scale θ d s by linarith only [k.factor.1])
  have hv := mul_le_mul_of_nonneg_right k.factor.2 (sub_nonneg.mpr he.le)
  have hs := sin_nonneg_of_nonneg_of_le_pi h.turn.1.le
    (by linarith only [h.turn.2,pi_gt_three])
  unfold offset
  rw [← sub_mul]
  have hm := mul_le_mul (hp.2.trans (hl.trans hv))
    ((sin_le h.turn.1.le).trans h.turn.2) hs (by linarith only [he])
  exact ⟨mul_nonneg hp.1 hs,by linarith only [hm,he]⟩

theorem increase (h : Data θ d r) (k : Data θ d s) (he : r < s) :
    size θ d s - size θ d r ∈ Icc ((s-r)/10) (s-r) := by
  have hp := h.shrink k he
  have hr := sine_rise h.radius k.radius he
  have hs := cosine_drop h.radius k.radius he
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ scale θ d s by linarith only [k.factor.1])
  have hy := mul_le_mul (hp.2.trans ht) (Aim.sin_width h.radius)
    (Latitude.widths_sin h.radius).le (hp.1.trans (hp.2.trans ht))
  have hl := mul_le_mul k.factor.1 hr (by linarith only [he])
    (by linarith only [k.factor.1])
  have hu := mul_le_mul k.factor.2
    ((le_abs_self _).trans ((abs_sin_sub_sin_le s r).trans_eq (abs_of_pos (sub_pos.mpr he))))
    (by linarith only [hr,he]) (by norm_num)
  unfold size
  exact ⟨by linarith only [hl,hy,he],by linarith only [hu,he,mul_nonneg hp.1 (Latitude.widths_sin h.radius).le]⟩

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
