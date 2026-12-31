module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All raised portions remain in a single display on the
reference equator. Its radius is proportional to the total length
of the aperture and its width is the physical height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Metric Biarc
open Strong.Hinge (arc)

variable {f : Frame} {c a s p m w r : ℝ} {z : ℂ}

namespace Size

variable (h : Size c a s w p m)
include h

theorem center_axis : axisX c ∈ Icc (start c a s) (stop c a s) := by
  have hh := gain (by linarith only [h.endpoints.1.1] : 0 < c-a-s/2)
    (show c-a-s/2 ≤ c by linarith only [h.span.1,h.depth.1])
  have hi := gain (by linarith only [h.center.1] : 0 < c)
    (show c ≤ c+a+s/2 by linarith only [h.span.1,h.depth.1])
  unfold start stop
  exact ⟨by linarith only [hh,h.span.1,h.depth.1],by linarith only [hi,h.span.1,h.depth.1]⟩

theorem whole (h₀ : Guide f (axisX c) 0 1) (hr : r ≤ stop c a s+p)
    (hz : z ∈ profile (start c a s) r w m) (hn : z ∉ arc f 0) :
    z ∈ f.disk (radius a s/1000000) ∧ -w ≤ f.score 0 (stereo z) := by
  rw [h₀.equator] at hn
  have hu : 0 ≤ stereo z 2 := le_of_not_gt fun he => hn ((stereo_sign z).mp he)
  obtain ⟨hb,hl,ht⟩ := (mem_below.mp
    (show stereo z ∈ (patch (start c a s) r w m).below from hz)).resolve_left hu.not_gt
  have hv := pos_of_mul_pos_right (hu.trans_lt hb) h.thickness.le
  have hj := (abs_le.mp (coord (stereo_unit z) 1)).2
  have hw : stereo z 2 ≤ w := hb.le.trans (mul_le_of_le_one_right h.thickness.le hj)
  have ha := pos_of_mul_pos_right (hu.trans_lt hl) h.rising.le
  have hk : run r (stereo z) < 0 := lt_of_not_ge fun hx =>
    (hu.trans_lt ht).not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.rising.le) hx)
  have hh : |run (axisX c) (stereo z)| ≤ 5*(a+s) := by
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr h.center_axis.1) hj
    have h₂ := mul_le_of_le_one_right
      (sub_nonneg.mpr (show axisX c ≤ stop c a s+p by
        linarith only [h.center_axis.2,h.small])) hj
    have h₃ := mul_le_mul_of_nonneg_right hr hv.le
    unfold run at *
    exact abs_le.mpr ⟨by linarith only [ha,h₁,h.length.2,h.center_axis.2,h.depth.1,h.span.1],
      by linarith only [hk,h₂,h₃,h.length.2,h.center_axis.1,h.pitch,h.small,h.span.1]⟩
  have hi := h₀.near hv
  rw [zero_mul,sub_zero,abs_of_nonneg hu,stereo_unit,sub_self,abs_zero] at hi
  refine ⟨?_,h₀.score hw h.thickness⟩
  change ‖stereo z-f.base‖ < radius a s/1000000
  unfold radius
  linarith only [hi,hh,hw,h.width,h.depth.1,h.span.1]

theorem equatorial : ∃ o : Frame, Guide o (axisX c) 0 1 ∧
    o.disk (radius a s) ⊆ ball (c:ℂ) (100*radius a s) := by
  have hx : c ∈ Icc (7/5:ℝ) (13/5) :=
    ⟨by linarith only [h.center.1],by linarith only [h.center.2]⟩
  obtain ⟨o,ho⟩ := make ((axis_bound hx).trans (by norm_num)) (show |(0:ℝ)| ≤ 1/2 by norm_num)
    (show (1:ℝ)^2 = 1 by norm_num)
  exact ⟨o,ho,(ho.contains h.center_bound (by linarith only [h.short] : radius a s ≤ 1/100)).trans
    (ball_subset_ball (by linarith only [h.positive]))⟩

end Size
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
