module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Display
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical displays centered at the origin of the stereographic
chart. The vertical axis is oriented so that the circle reflection
maps the side already read to the lower half plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Set Biarc
open scoped RealInnerProductSpace

variable {l w a : ℝ} {z : ℂ}

open Matrix WithLp

def axial (f : Frame) : Frame where
  base := toLp 2 ![1,0,0]
  normal := toLp 2 ![0,0,-1]
  hand := f.hand
  bb := by rw [dot,vec3_dotProduct]; norm_num
  nn := by rw [dot,vec3_dotProduct]; norm_num
  bn := by rw [dot,vec3_dotProduct]; norm_num
  hh := f.hh

variable (f : Frame)

theorem axial_ok : -(3/4 : ℝ) ≤ (axial f).base 0 := by
  change -(3/4 : ℝ) ≤ 1
  norm_num

theorem axial_chord (z : ℂ) :
    ‖stereo z - (axial f).base‖^2 = 4 * ‖z‖^2 / (4+‖z‖^2) := by
  have h := chord (axial f).norm_base (stereo_unit z)
  rw [dot,vec3_dotProduct] at h
  change 1-(1*stereo z 0+0*stereo z 1+0*stereo z 2) = _ at h
  rw [stereo_zero] at h
  field_simp at h ⊢
  linarith only [h]

theorem axial_score (a : ℝ) (z : ℂ) :
    (axial f).score a (stereo z) = (2*a*‖z‖^2+4*z.im)/(4+‖z‖^2) := by
  rw [Frame.score_eq,dot,dot,vec3_dotProduct,vec3_dotProduct]
  change a*(1-(1*stereo z 0+0*stereo z 1+0*stereo z 2)) -
    (0*stereo z 0 + 0*stereo z 1 + (-1)*stereo z 2) = _
  rw [stereo_zero,stereo_two]
  field_simp
  ring

theorem axial_mem (hz : ‖z‖ < l) : z ∈ (axial f).disk l := by
  have ht : ‖stereo z - (axial f).base‖^2 ≤ ‖z‖^2 := by
    rw [axial_chord,div_le_iff₀ (by positivity : 0 < 4+‖z‖^2)]
    linarith only [sq_nonneg (‖z‖^2)]
  exact lt_of_le_of_lt ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht) hz

theorem axial_bound (hl : l ≤ 1) (hz : z ∈ (axial f).disk l) : ‖z‖ < 2*l := by
  change ‖stereo z - (axial f).base‖ < l at hz
  have hp := (norm_nonneg _).trans_lt hz
  have h₁ := (sq_lt_sq₀ (norm_nonneg _) hp.le).mpr hz
  rw [axial_chord,div_lt_iff₀ (by positivity : 0 < 4+‖z‖^2)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hl 2) (sq_nonneg ‖z‖)
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*l)).mp
  linarith only [h₁,h₂,sq_nonneg ‖z‖]

theorem axial_radius (hl : l ∈ Ioc (0:ℝ) (1/100)) :
    ∃ r ∈ Icc l (2*l), (axial f).disk l = Metric.ball 0 r := by
  have hp := hl.1
  have hh : l^2 ≤ (1/100:ℝ)^2 := pow_le_pow_left₀ hp.le hl.2 2
  have he : 0 < 4-l^2 := by linarith only [hh]
  let r := Real.sqrt (4*l^2/(4-l^2))
  have hr : 0 < r := by unfold r; positivity
  have hz : r^2 = 4*l^2/(4-l^2) := Real.sq_sqrt (by positivity)
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · rw [← sq_le_sq₀ hp.le hr.le,hz,le_div_iff₀ he]
    linarith only [sq_nonneg (l^2)]
  · rw [← sq_le_sq₀ hr.le (by positivity : 0 ≤ 2*l),hz,div_le_iff₀ he]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg l),sq_nonneg l]
  ext z
  rw [mem_ball_zero_iff]
  change ‖stereo z - (axial f).base‖ < l ↔ _
  rw [← sq_lt_sq₀ (norm_nonneg _) hp.le,axial_chord,
    div_lt_iff₀ (by positivity : 0 < 4+‖z‖^2),
    ← sq_lt_sq₀ (norm_nonneg _) hr.le,hz,lt_div_iff₀ he]
  constructor <;> intro h <;> linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
