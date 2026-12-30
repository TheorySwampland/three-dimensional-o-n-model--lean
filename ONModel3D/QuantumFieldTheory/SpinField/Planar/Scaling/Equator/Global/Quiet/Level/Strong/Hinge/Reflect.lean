module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single circle reflection flattens the boundary of the axial
cap. Its distortion is bounded uniformly, including the straight
reflection in the zero curvature case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Set Biarc
open scoped RealInnerProductSpace

variable {l w a : ℝ} {z : ℂ}

open scoped ComplexConjugate
open Corner (circle flip_eq)

def pole (a : ℝ) : ℂ := ⟨0,-2/a⟩

def denom (a : ℝ) (z : ℂ) := 1+a*z.im+(a/2)^2*‖z‖^2

def flatten (a : ℝ) (z : ℂ) := if a = 0 then conj z else circle (pole a) |2/a| z

theorem flatten_twice (a : ℝ) (z : ℂ) : flatten a (flatten a z) = z := by
  by_cases ha : a = 0
  · simp [flatten,ha]
  simpa only [flatten,ite_eq_right ha] using Disk.circle_twice (pole a) (s := |2/a|)
    (abs_pos.mpr (div_ne_zero two_ne_zero ha)) z

theorem denom_pos (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/100) :
    1/2 ≤ denom a z := by
  have hi := (Complex.abs_im_le_norm z).trans hz
  have h := mul_le_mul ha hi (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  unfold denom
  linarith only [(abs_le.mp h).1,mul_nonneg (sq_nonneg (a/2)) (sq_nonneg ‖z‖)]

theorem pole_dist (ha : a ≠ 0) (z : ℂ) :
    ‖z - pole a‖^2 = (2/a)^2 * denom a z := by
  simp only [denom,pole,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  field_simp
  ring

theorem pole_ne (ha : |a| ≤ 11) (ha' : a ≠ 0) (hz : ‖z‖ ≤ 1/100) : z ≠ pole a := by
  have hp : 0 < denom a z := lt_of_lt_of_le (by norm_num) (denom_pos ha hz)
  have h : 0 < ‖z - pole a‖^2 := by
    rw [pole_dist ha']
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero two_ne_zero ha')) hp
  rintro rfl
  simp at h

theorem flatten_components (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/100) :
    (flatten a z).re = z.re / denom a z ∧
    (flatten a z).im = -(a/2*‖z‖^2+z.im)/denom a z := by
  by_cases h : a = 0
  · simp [h,flatten,denom]
  have hp : 0 < denom a z := lt_of_lt_of_le (by norm_num) (denom_pos ha hz)
  rw [flatten,ite_eq_right h,circle,flip_eq,pole_dist h,sq_abs,smul_smul]
  have he : (2/a)^2 * ((2/a)^2 * denom a z)⁻¹ = (denom a z)⁻¹ := by
    field_simp
  rw [he]
  simp only [pole,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    Complex.sub_re,Complex.sub_im,smul_eq_mul]
  constructor
  · ring
  field_simp
  unfold denom
  ring

theorem flatten_norm (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/100) :
    ‖flatten a z‖ ≤ 2*‖z‖ := by
  obtain ⟨hre,him⟩ := flatten_components ha hz
  have hu := denom_pos ha hz
  have hp : 0 < denom a z := lt_of_lt_of_le (by norm_num) hu
  have he : ‖flatten a z‖^2 = ‖z‖^2 / denom a z := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hre,him]
    field_simp
    simp only [denom,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖z‖)).mp
  rw [he,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ‖z‖),sq_nonneg ‖z‖]

theorem flatten_score (f : Frame) (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/100) :
    -(flatten a z).im = (axial f).score a (stereo z) *
      ((4+‖z‖^2)/(4*denom a z)) := by
  have hp : 0 < denom a z := lt_of_lt_of_le (by norm_num) (denom_pos ha hz)
  rw [(flatten_components ha hz).2,axial_score]
  field_simp
  ring

theorem flatten_below (f : Frame) (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/100) :
    (flatten a z).im < 0 ↔ z ∈ arc (axial f) a := by
  have hp : 0 < denom a z := lt_of_lt_of_le (by norm_num) (denom_pos ha hz)
  rw [← neg_pos,flatten_score f ha hz,mul_pos_iff_of_pos_right (by positivity)]
  rfl

theorem flatten_thin (f : Frame) (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/100)
    (hw : 0 < w) (he : (axial f).score a (stereo z) ∈ Icc (-w) 0) :
    (flatten a z).im ∈ Ico 0 (4*w) := by
  have hu := denom_pos ha hz
  have hp : 0 < denom a z := lt_of_lt_of_le (by norm_num) hu
  let k := (4+‖z‖^2)/(4*denom a z)
  have hk : 0 < k := by unfold k; positivity
  have hk' : k < 4 := by
    unfold k
    rw [div_lt_iff₀ (by positivity : 0 < 4*denom a z)]
    linarith only [hu,pow_le_pow_left₀ (norm_nonneg _) hz 2]
  have h := flatten_score f ha hz
  change -(flatten a z).im = (axial f).score a (stereo z) * k at h
  have h₁ := mul_le_mul_of_nonneg_right he.1 hk.le
  have h₂ := mul_nonpos_of_nonpos_of_nonneg he.2 hk.le
  constructor <;> linarith only [h,h₁,h₂,mul_lt_mul_of_pos_left hk' hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
