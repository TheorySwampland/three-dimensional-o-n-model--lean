module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Shade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Treat the two endpoint axes and the pole step in a common meridian coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

structure Span (d a u w : ℝ) : Prop where
  axial : |cos a - cos d| ≤ w^2
  radial : |sin a*cos u - sin d| ≤ w^2
  cross : |sin a*sin u| ≤ w

theorem small_cos (h : |u| ≤ w) : |cos u - 1| ≤ w^2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  linarith only [one_sub_sq_div_two_le_cos (x := u),h₁,sq_nonneg u]

theorem Span.same (h : |u| ≤ w) (d : ℝ) : Span d d u w := by
  refine ⟨by rw [sub_self,abs_zero]; exact sq_nonneg w,?_,?_⟩
  · rw [← mul_sub_one,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one d)).trans (small_cos h)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one d)).trans
    ((abs_sin_le_abs (x := u)).trans h)

theorem Span.pole (h : |a| ≤ w) : Span 0 a (π/2) w := by
  constructor
  · rw [cos_zero]
    exact small_cos h
  · rw [cos_pi_div_two,mul_zero,sin_zero,sub_self,abs_zero]
    exact sq_nonneg _
  rw [sin_pi_div_two,mul_one]
  exact (abs_sin_le_abs (x := a)).trans h

theorem Span.opposite (h : Span d a u w) : Span d a (-u) w := by
  refine ⟨h.axial,?_,?_⟩
  · simpa only [cos_neg] using h.radial
  simpa only [sin_neg,mul_neg,abs_neg] using h.cross

theorem axis_meridian (s t : ℝ) : northward s (axis t s) = 0 := by
  simp only [northward,axis,Tip.seamFrame,Turn.frame,Turn.longitude,Tip.meridianFrame,
    triple_zero,triple_one,triple_two]
  ring

theorem angular (s t a b : ℝ) :
    altitude a s (axis b t) = cos a*cos b+sin a*sin b*cos (s-t) := by
  simpa only [show t+(s-t)=s by ring] using polar a t b (s-t)

theorem Span.gap (h : Span d a u w) (hw : 0 < w) (s : ℝ) :
    ‖axis a (s+u)-axis a (s-u)‖ ≤ 1000000*w := by
  have hm := chord (axis_norm a (s-u)) (axis_norm a (s+u))
  rw [axis_dot,angular,show s-u-(s+u) = -(2*u) by ring,cos_neg,cos_two_mul] at hm
  have hi := pow_le_pow_left₀ (abs_nonneg _) h.cross 2
  rw [sq_abs] at hi
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  linarith only [hm,hi,sq_nonneg w,sin_sq_add_cos_sq a,
    congrArg (fun t => sin a^2 * t) (sin_sq_add_cos_sq u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
