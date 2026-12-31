module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A reference equator through a real point in the physical
chart. In this neighborhood, chord distance and physical distance
are comparable with an absolute constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Metric Biarc
open scoped RealInnerProductSpace
open Strong.Hinge (arc)

variable {f : Frame} {x c a s p m w r u e t : ℝ} {z : ℂ}

theorem unproject (hx : x ∈ Icc (1:ℝ) 3) (hz : ‖z‖ ≤ 6) :
    ‖z-(x:ℂ)‖ ≤ 10*‖stereo z-stereo (x:ℂ)‖ := by
  have hx' : ‖(x:ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hx.1)]
    exact hx.2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Strong.Chord.distance_sq,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh : (4+‖z‖^2)*(4+‖(x:ℂ)‖^2) ≤ 40*13 :=
    mul_le_mul (by linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2])
      (by linarith only [pow_le_pow_left₀ (norm_nonneg _) hx' 2]) (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z-(x:ℂ)‖),sq_nonneg ‖z-(x:ℂ)‖]

theorem Guide.locate (h : Guide f (axisX x) u e) (hx : x ∈ Icc (1:ℝ) 3) :
    ‖stereo (x:ℂ)-f.base‖ ≤ 2*|u| := by
  have he : run (axisX x) (stereo (x:ℂ)) = 0 := by
    rw [stereo_run (by simpa only [Complex.ofReal_re] using zero_lt_one.trans_le hx.1)]
    simp [along]
  have hp := stereo_lower (z := (x:ℂ)) hx (by simp)
  have hb := h.near (by linarith only [hp] : 0 < stereo (x:ℂ) 1)
  have hi : stereo (x:ℂ) 2 = 0 := by simp [stereo_two]
  rw [he,abs_zero,hi,zero_sub,abs_neg,abs_mul,stereo_unit,sub_self,abs_zero] at hb
  linarith only [hb,mul_le_of_le_one_right (abs_nonneg u) (coord (stereo_unit (x:ℂ)) 1)]

theorem Guide.real (h : Guide f (axisX x) 0 e) (hx : x ∈ Icc (1:ℝ) 3) :
    stereo (x:ℂ) = f.base := by
  have hh := h.locate hx
  rw [abs_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem Guide.equator (h : Guide f x 0 e) :
    arc f 0 = {z : ℂ | z.im < 0} := by
  ext z
  change 0 < 0-⟪f.normal+(0:ℝ) • f.base,stereo z⟫ ↔ z.im < 0
  rw [zero_smul,add_zero,zero_sub,h.normal,zero_mul,sub_zero,neg_pos,← stereo_sign z]
  have hu : 0 < f.normal 2 := by linarith only [h.up]
  constructor
  · exact fun ht => lt_of_not_ge fun he => ht.not_ge (mul_nonneg hu.le he)
  exact fun ht => mul_neg_of_pos_of_neg hu ht

theorem Guide.score (h : Guide f x 0 e) (hy : stereo z 2 ≤ w) (hw : 0 < w) :
    -w ≤ f.score 0 (stereo z) := by
  rw [Frame.score,Frame.pole,zero_smul,add_zero,h.normal,zero_mul,sub_zero,zero_sub,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left hy (by linarith only [h.up])).trans
    (mul_le_of_le_one_left hw.le h.normal_le)

theorem Guide.contains (h : Guide f (axisX x) 0 e) (hx : x ∈ Icc (1:ℝ) 3)
    (ht : t ≤ 1/100) : f.disk t ⊆ ball (x:ℂ) (10*t) := by
  intro z hz
  have hh : ‖stereo z-f.base‖ < t := hz
  have hb := unproject hx (stereo_bound h.anchor (hh.le.trans ht)).le
  rw [h.real hx] at hb
  rw [mem_ball,dist_eq_norm]
  linarith only [hb,hh]

theorem Size.middle_point (h : Size c a s w p m)
    (hr : r ∈ Ico (start c a s+10^7*p) (stop c a s)) :
    ∃ x ∈ Icc (c-a-s/2) (c+a+s/2), axisX x = r-100*p := by
  have ha : ContinuousOn axisX (Icc (c-a-s/2) (c+a+s/2)) := by
    unfold axisX
    refine (continuousOn_id.div_const _).sub (continuousOn_const.div continuousOn_id ?_)
    intro z hz
    change z ≠ 0
    linarith only [hz.1,h.endpoints.1.1]
  exact intermediate_value_Icc (by linarith only [h.span.1,h.depth.1]) ha
    (show r-100*p ∈ Icc (start c a s) (stop c a s) from
      ⟨by linarith only [hr.1,h.small],by linarith only [hr.2,h.small]⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
