module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A single great-circle reflection changes any of the oblique
height functions to the north-pole height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere

open MeasureTheory Filter Real Set Metric
open EuclideanGeometry (inversion inversion_eq_center inversion_injective
  inversion_involutive hasFDerivAt_inversion)
open scoped Topology InnerProductSpace

variable {z w : ℂ} {R θ : ℝ}

open Refined.Latitude (height belt sin_pos_belt)

def north (r : ℝ) := (4-r^2)/(4+r^2)

theorem north_scale (z : ℂ) : north ‖z‖ = 2*scale z - 1 := by
  unfold north scale
  field_simp
  ring

private theorem centre (ht : θ ∈ belt) :
    ∃ u : ℝ, cos θ = (u^2-4)/(4+u^2) ∧ sin θ = -4*u/(4+u^2) := by
  have hp : 0 < 1 - cos θ := by
    have hs := sq_pos_of_pos (sin_pos_belt ht)
    nlinarith only [hs,sin_sq_add_cos_sq θ]
  let u := -2*sin θ/(1-cos θ)
  have hu : u*(1-cos θ) = -2*sin θ := div_mul_cancel₀ _ hp.ne'
  have he : (4+u^2)*(1-cos θ) = 8 := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination 4 * (sin_sq_add_cos_sq θ) + (u*(1-cos θ)-2*sin θ) * hu
  refine ⟨u,(eq_div_iff (by positivity)).mpr (by linarith only [he]),?_⟩
  apply (eq_div_iff (by positivity)).mpr
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc,he,mul_assoc,hu]
  ring

private theorem square (z : ℂ) (u : ℝ) :
    ‖z-(u:ℂ)‖^2 = ‖z‖^2 - 2*z.re*u + u^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem north_turn {u : ℝ} (hc : cos θ = (u^2-4)/(4+u^2))
    (hs : sin θ = -4*u/(4+u^2)) (hz : z ≠ (u:ℂ)) :
    north ‖turn u z‖ = Latitude.height θ 0 z := by
  have he : scale (turn u z) = scale z / ratio u z := by
    rw [eq_div_iff (ratio_pos hz).ne',mul_comm,invariant hz]
  rw [north_scale,he,scale,ratio,div_div_eq_mul_div,square,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Latitude.height,cos_zero,sin_zero,hc,hs]
  field_simp
  ring

theorem mean_height (ht : θ ∈ belt) (F : ℝ → ℝ) :
    mean (fun z => F (Latitude.height θ 0 z)) = mean (fun z => F (north ‖z‖)) := by
  obtain ⟨u,hc,hs⟩ := centre ht
  rw [transport (u:ℂ) (fun z => F (north ‖z‖))]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne (u:ℂ)] with z hz
  dsimp only [Function.comp_apply]
  rw [north_turn hc hs hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere
end
