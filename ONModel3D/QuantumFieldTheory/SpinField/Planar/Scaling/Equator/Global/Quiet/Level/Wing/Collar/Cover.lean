module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every point in the unread part of the slit lies near one of
the two marked points. Select the arm by the sign of the tangent
coordinate, then estimate its actual score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Set Real Metric Biarc
open scoped RealInnerProductSpace

variable {f : Frame} {p : ℝ × ℝ} {w l b s a : ℝ} {z : ℂ}

namespace Label

variable (h : Label f p w l b s)
include h

theorem room_at (hc : |cut w l b z| ≤ 51*b) :
    s+8*b < l/6-|offset w l z| ∧ w/2 ≤ Collar.radius z ∧ Collar.radius z < w := by
  have hh := h.room.short hc
  exact ⟨by linarith only [hh,h.level.2,h.room.thin,h.room.pos],
    h.room.interval (hh.trans (by linarith only [h.room.thin,h.room.pos]))⟩

theorem deep (hz : s < shell f p w l z) (hu : shell f p w l z ≤ s+8*b)
    (hc : |cut w l b z| ≤ 51*b) :
    |⟪f.normal,stereo z⟫| ≤ 10*w^2 := by
  obtain ⟨ht,hl,hr⟩ := h.room_at hc
  have hw := h.room.scale.1
  have hp : w/4 ≤ Collar.radius z := by linarith only [hl,hw]
  have hd : ‖stereo z-f.base‖ ≤ w := by rw [h.base]; exact hr.le
  have hi := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have ha (a : ℝ) (h₁ : |a| ≤ 10) (h₂ : s < depth w a z) :
      ⟪f.normal,stereo z⟫ ≤ 10*w^2 := by
    have hh := (depth_iff h.base h.normal hw hp a s).mp h₂
    rw [f.score_chord _ (stereo_unit z)] at hh
    linarith only [hh,hi,sq_nonneg w,mul_le_mul_of_nonneg_right
      (abs_le.mp (h.room.shifted h₁ ⟨h.level.1.le,h.level.2⟩)).2 (sq_nonneg ‖stereo z-f.base‖)]
  have hb (a : ℝ) (h₁ : |a| ≤ 10) (h₂ : depth w a z ≤ s+8*b) :
      -(10*w^2) ≤ ⟪f.normal,stereo z⟫ := by
    have hs : shift w (s+8*b) ≤ 1 := by
      rw [shift,div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ h.room.length.1.le h.room.length.2 2,
        h.room.narrow,h.level.2,h.room.pos]
    have hh := le_of_not_gt fun hh => h₂.not_gt ((depth_iff h.base h.normal hw hp a (s+8*b)).mpr hh)
    rw [f.score_chord _ (stereo_unit z)] at hh
    have he : -11 ≤ a-shift w (s+8*b) := by linarith only [(abs_le.mp h₁).1,hs]
    linarith only [hh,hi,sq_nonneg w,mul_le_mul_of_nonneg_right he (sq_nonneg ‖stereo z-f.base‖)]
  rw [shell,cap,min_le_iff] at hu
  have hh := (max_le_iff.mp (hu.resolve_left ht.not_ge)).1
  rw [shell,cap,lt_min_iff,lt_max_iff,lt_max_iff] at hz
  refine abs_le.mpr ⟨(min_le_iff.mp hh).elim (hb _ h.bounds.1) (hb _ h.bounds.2),?_⟩
  rcases hz.2 with h₁|h₁|h₁
  · exact ha _ h.bounds.1 (lt_min_iff.mp h₁).1
  · exact ha _ h.bounds.1 (lt_min_iff.mp h₁).2
  exact ha _ h.bounds.2 (lt_min_iff.mp h₁).2

theorem forward_sign (hz : s < shell f p w l z) (hu : shell f p w l z ≤ s+8*b)
    (hc : |cut w l b z| ≤ 51*b) :
    ∃ i, s+8*b < sign i*coord f (stereo z) := by
  have hn := h.deep hz hu hc
  obtain ⟨-,hl,hr⟩ := h.room_at hc
  unfold Collar.radius at hl hr
  rw [← h.base] at hl hr
  have hi := Pivot.tangent_chord f (stereo_unit z) (hr.le.trans (h.room.scale.2.trans (by norm_num)))
  have hh : s+8*b < |coord f (stereo z)| := by
    unfold coord
    linarith only [hi,hn,hl,h.level.2,h.room.scale_gap,h.room.scale.1,
      mul_le_mul_of_nonneg_right h.room.scale.2 h.room.scale.1.le]
  rcases le_total 0 (coord f (stereo z)) with hs|hs
  · exact ⟨true,by simpa only [sign,ite_true,one_mul,abs_of_nonneg hs] using hh⟩
  exact ⟨false,by simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul,abs_of_nonpos hs] using hh⟩

theorem cover (hz : s < shell f p w l z) (hu : shell f p w l z ≤ s+8*b)
    (hc : |cut w l b z| ≤ 51*b) : ∃ i, z ∈ h.view i := by
  obtain ⟨i,hi⟩ := h.forward_sign hz hu hc
  obtain ⟨ht,hl,hr⟩ := h.room_at hc
  have hb := h.room.pos
  have hs := h.level.1
  have hw := h.room.scale.1
  have hh : s < depth w (bend p i) z := (shell_inside hs.le
    (show s < sign i*coord f (stereo z) by linarith only [hi,hb])
    (by linarith only [ht,hb])).mp hz
  have hh' : depth w (bend p i) z ≤ s+8*b := le_of_not_gt fun he =>
    hu.not_gt ((shell_inside (by positivity) hi ht).mpr he)
  have hd := exact_score h.base h.normal hw (show w/4 ≤ Collar.radius z by
    linarith only [hl,hw]) (bend p i) s
  have he : |f.score (active p w s i) (stereo z)| ≤ 4096*b := by
    rw [active,hd,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hh.le))]
    have hn : (Collar.radius z)^2/2*(1024/w^2) ≤ 512 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (show 0 ≤ Collar.radius z from norm_nonneg _) hr.le 2]
    exact (mul_le_mul hn (show depth w (bend p i) z-s ≤ 8*b by linarith only [hh'])
      (sub_nonneg.mpr hh.le) (by norm_num)).trans_eq (by ring)
  refine ⟨i,?_,hz⟩
  change ‖stereo z-(h.forward i).base‖ < _
  rw [h.base_at]
  refine distance_bound ⟨hw,h.room.scale.2.trans (by norm_num)⟩ hb (h.bend_bound i)
    (h.unit i) (stereo_unit z) ?_ ?_ ?_ ?_ (sign_abs i) (h.tangent i)
    (by linarith only [hi,hb,hs])
  · rw [h.radius,center]
    linarith only [h.room.length.1]
  · rw [h.base]
    exact hr.le
  · rw [h.radius,h.base]
    exact h.room.short hc
  rw [score_at,sub_zero]
  exact he

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
