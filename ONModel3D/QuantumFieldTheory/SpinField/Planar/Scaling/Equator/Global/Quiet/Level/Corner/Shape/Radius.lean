module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The polar angle in a plane chart with equatorial radius two.
Clipping to a compact angular interval gives global bounds and leaves
a common open window for the variable base radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

def angle (z : ℂ) : ℝ := 2 * arctan (‖z‖/2)

def radius (r : ℝ) : ℝ := 2 * tan (r/2)

def clip (a b r : ℝ) : ℝ := max a (min b r)

structure Zone (a b : ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  top : b < π

structure Room (a b α β : ℝ) : Prop extends Zone a b where
  lower : a < α
  upper : β < b

theorem continuous_angle : Continuous angle := by
  unfold angle
  fun_prop

theorem angle_zero : angle 0 = 0 := by simp [angle]

theorem angle_pos (hz : z ≠ 0) : 0 < angle z :=
  mul_pos two_pos (arctan_pos.mpr (half_pos (norm_pos_iff.mpr hz)))

theorem radius_angle (z : ℂ) : radius (angle z) = ‖z‖ := by
  rw [radius,angle,mul_div_cancel_left₀ _ two_ne_zero,tan_arctan,mul_div_cancel₀ _ two_ne_zero]

theorem angle_lt_iff (hr : r ∈ Ioo 0 π) : angle z < r ↔ ‖z‖ < radius r := by
  have ht : arctan (tan (r/2)) = r/2 :=
    arctan_tan (by linarith only [hr.1,pi_pos]) (by linarith only [hr.2])
  rw [angle,radius,← lt_div_iff₀' two_pos,← ht,arctan_lt_arctan_iff,div_lt_iff₀' two_pos,tan_arctan]

theorem radius_pos (hr : r ∈ Ioo 0 π) : 0 < radius r :=
  mul_pos two_pos (tan_pos_of_pos_of_lt_pi_div_two (half_pos hr.1) (by linarith only [hr.2]))

theorem radius_strict (hr : r ∈ Ioo 0 π) (hs : s ∈ Ioo 0 π) (h : r < s) :
    radius r < radius s :=
  mul_lt_mul_of_pos_left (tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos hr.1).le
    (by linarith only [hs.2]) (by linarith only [h])) two_pos

theorem continuous_clip (a b : ℝ) : Continuous (clip a b) := by
  unfold clip
  fun_prop

theorem clip_mono (a b : ℝ) : Monotone (clip a b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_eq (hr : r ∈ Icc a b) : clip a b r = r :=
  (congrArg (max a) (min_eq_right hr.2)).trans (max_eq_right hr.1)

theorem Zone.clip_mem (w : Zone a b) (r : ℝ) : clip a b r ∈ Icc a b :=
  ⟨le_max_left ..,max_le w.lt.le (min_le_left ..)⟩

theorem Zone.inside (w : Zone a b) : Icc a b ⊆ Ioo 0 π :=
  fun _ h => ⟨w.pos.trans_le h.1,h.2.trans_lt w.top⟩

theorem Zone.radius_lipschitz (w : Zone a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, |radius r - radius s| ≤ C * |r-s| := by
  have ha := w.pos
  have hb := (w.inside (right_mem_Icc.mpr w.lt.le))
  have hc : 0 < cos (b/2) := cos_pos_of_mem_Ioo
    ⟨by linarith only [hb.1,pi_pos],by linarith only [hb.2]⟩
  have hd (x : ℝ) (hx : x ∈ Icc a b) : cos (b/2) ≤ cos (x/2) :=
    cos_le_cos_of_nonneg_of_le_pi (half_pos (ha.trans_le hx.1)).le
      (by linarith only [hb.2,pi_pos]) (by linarith only [hx.2])
  refine ⟨(cos (b/2)^2)⁻¹,by positivity,fun r hr s hs => ?_⟩
  have h₁ := hc.trans_le (hd _ hr)
  have h₂ := hc.trans_le (hd _ hs)
  have he : radius r - radius s = 2*sin ((r-s)/2) / (cos (r/2)*cos (s/2)) := by
    rw [radius,radius,tan_eq_sin_div_cos,tan_eq_sin_div_cos,sub_div,sin_sub]
    field_simp
  have hl : 2*|sin ((r-s)/2)| ≤ |r-s| := by
    have hh := abs_sin_le_abs (x := (r-s)/2)
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)] at hh
    linarith only [hh]
  rw [he,abs_div,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2),abs_of_pos (mul_pos h₁ h₂),← div_eq_inv_mul]
  exact div_le_div₀ (abs_nonneg _) hl (sq_pos_of_pos hc)
    (by rw [sq]; exact mul_le_mul (hd _ hr) (hd _ hs) hc.le h₁.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
