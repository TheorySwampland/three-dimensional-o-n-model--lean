module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A circle through the pivot has a particularly simple equation.
Its opposite cap has the negative curvature and the opposite score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Biarc
open Strong.Hinge (arc arc_open)

def axis (t : ℝ) : Frame where
  base := north
  normal := triple 0 (-sin t) (cos t)
  hand := 1
  bb := north_inner _
  nn := by
    rw [dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two]
    linarith only [sin_sq_add_cos_sq t]
  bn := north_inner _
  hh := one_pow _

theorem axis_base (t : ℝ) : (axis t).base = stereo 0 := by
  change north = _
  apply space_ext <;> norm_num [stereo_zero,stereo_one,stereo_two,north,triple_zero,
    triple_one,triple_two]

def level (a t : ℝ) (z : ℂ) := a*‖z‖^2/2 - (spin (-t) z).im

theorem level_score (a t : ℝ) (z : ℂ) :
    (axis t).score a (stereo z) = (4/(4+‖z‖^2))*level a t z := by
  rw [Frame.score_eq]
  simp only [axis,north,stereo_inner,triple_zero,triple_one,triple_two,
    level,spin_im,cos_neg,sin_neg]
  field_simp
  ring

theorem opposite_score (a t : ℝ) (z : ℂ) :
    (axis (t+π)).score (-a) (stereo z) = -(axis t).score a (stereo z) := by
  rw [level_score,level_score]
  simp only [level,spin_im,cos_neg,sin_neg,cos_add_pi,sin_add_pi]
  ring

theorem lower_iff {a t : ℝ} {z : ℂ} : z ∈ arc (axis t) a ↔ 0 < level a t z := by
  change 0 < (axis t).score a (stereo z) ↔ _
  rw [level_score]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem upper_iff {a t : ℝ} {z : ℂ} : z ∈ arc (axis (t+π)) (-a) ↔ level a t z < 0 := by
  change 0 < (axis (t+π)).score (-a) (stereo z) ↔ _
  rw [opposite_score,level_score,← mul_neg,← neg_pos]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem swing_arc (a t : ℝ) : swing (arc (axis 0) a) t = arc (axis t) a := by
  ext z
  rw [swing,mem_preimage,lower_iff,lower_iff,level,level,neg_zero,spin_zero,spin_norm]

theorem level_upper {a t : ℝ} {z : ℂ} (ha : |a| ≤ 11)
    (hz : ‖z‖ ≤ 1/100) : level a t z ≤ 2*‖z‖ := by
  have hi := (abs_le.mp (Complex.abs_im_le_norm (spin (-t) z))).1
  rw [spin_norm] at hi
  unfold level
  linarith only [hi,mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right hz (norm_nonneg z),norm_nonneg z]

theorem level_side {a t : ℝ} {z : ℂ} (ha : |a| ≤ 11) (ht : t ∈ short)
    (hz : ‖z‖ ≤ 1/100) (hs : 0 ≤ level a t z) : z.im ≤ ‖z‖/4 := by
  have hd := spin_delta_im (-t) z
  rw [abs_neg,abs_of_nonneg ht.1] at hd
  unfold level at hs
  linarith only [hs,(abs_le.mp hd).1,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z),
    mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right hz (norm_nonneg z),norm_nonneg z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
