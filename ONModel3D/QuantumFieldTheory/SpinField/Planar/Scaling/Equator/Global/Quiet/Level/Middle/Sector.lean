module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Away from the two tips a sufficiently small tube agrees
with its first cap. The observation region misses the comparison disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

variable {θ r q w t h d k : ℝ} {a : Axis} {y : Space} {z : ℂ}

theorem east_error (hy : ‖y‖ = 1) (k : ℝ) : |east k y - y 1| ≤ |k| := by
  have h := (component ((turn (-k)).act y - y) 1).trans (rotate_le hy _)
  change |cos (-k)*y 1 - sin (-k)*y 2 - y 1| ≤ |-k| at h
  simpa only [abs_neg,cos_neg,sin_neg,neg_mul,sub_neg_eq_add,east] using h

theorem north_error (hy : ‖y‖ = 1) (k : ℝ) : |northward k y - y 2| ≤ |k| := by
  have h := (component ((turn (-k)).act y - y) 2).trans (rotate_le hy _)
  change |sin (-k)*y 1 + cos (-k)*y 2 - y 2| ≤ |-k| at h
  rw [abs_neg,sin_neg,cos_neg,neg_mul,add_comm,← sub_eq_add_neg] at h
  exact h

theorem height_error (hy : ‖y‖ = 1) (θ k : ℝ) :
    |altitude θ k y - altitude θ 0 y| ≤ |k| := by
  rw [altitude,altitude,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans ?_
  simpa only [east,sin_zero,cos_zero,zero_mul,one_mul,add_zero] using east_error hy k

namespace Location

variable (b : Location a θ r q w t)
include b

theorem sector (hd : ‖y-(a.old θ r).base‖ < 4*w) (hy : ‖y‖ = 1)
    (hk : |k| ≤ q/100) {s : ℝ} (hl : k ≤ s) (hu : s-k ≤ π+π/2) :
    altitude θ s y ≤ altitude θ k y := by
  obtain ⟨hc,hx,hv⟩ := b.local_window hd
  have he := abs_le.mp ((east_error hy k).trans hk)
  have hn := abs_le.mp ((north_error hy k).trans hk)
  have hr : northward k y ≤ 0 := by linarith only [hc,hn.2,b.positive]
  have hb : |northward k y| ≤ east k y := by
    rw [abs_of_nonpos hr]
    linarith only [hx,hv,hn.1,he.1,b.small]
  have hi := east_start ((abs_nonneg _).trans hb) hr hb
    (t := s-k) ⟨sub_nonneg.mpr hl,hu⟩
  rw [show k+(s-k)=s by ring] at hi
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (sin_pos_belt b.angle).le)

theorem local_cap (hz : ‖stereo z-(a.old θ r).base‖ < 4*w)
    (hk : |k| ≤ q/100) (hh : h ∈ Icc 0 1) (hl : k ≤ 0) :
    z ∈ tube (θ,r) k h ↔ 0 < (a.frame θ r k).score (bend r) (stereo z) := by
  rw [mem_tube_altitude b.angle b.radius,a.axis_score _ _ _ _ b.sin_pos.ne',div_pos_iff_of_pos_right b.sin_pos,
    sub_pos]
  refine ⟨?_,fun he => ⟨k,⟨le_rfl,hl.trans hh.1⟩,he⟩⟩
  rintro ⟨s,hs,he⟩
  exact he.trans_le (b.sector hz (stereo_unit _) hk hs.1
    (by linarith only [hs.2,hh.2,pi_gt_three,(abs_le.mp hk).1,b.small]))

theorem away (hh : 0 ≤ h) (hd : 0 ≤ d) :
    Disjoint (remote (θ,r) h d) ((a.old θ r).disk (4*w)) := by
  refine disjoint_left.mpr fun z hz hf => ?_
  obtain ⟨⟨s,hs,he⟩,hm⟩ := remote_altitude b.angle b.radius hz
  have hi := b.sector (y := stereo z) hf (stereo_unit _) (k := 0)
    (by rw [abs_zero]; exact div_nonneg b.positive.le (by norm_num))
    hs.1 (by linarith only [hs.2,hd])
  exact he.not_ge (hi.trans (hm 0 ⟨neg_nonpos.mpr hd,hh⟩))

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
