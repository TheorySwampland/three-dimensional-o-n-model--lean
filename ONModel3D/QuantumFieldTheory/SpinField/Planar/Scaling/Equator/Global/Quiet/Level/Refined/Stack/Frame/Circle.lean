module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The linear equation of a lifted circle. The length of the tangential
component at any point on the circle is its dilated planar radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc Matrix WithLp
open scoped RealInnerProductSpace

variable {o R : ℝ} {c z : ℂ}

def offset (o : ℝ) (c : ℂ) (R : ℝ) := 1 + o^2*(‖c‖^2-R^2)/4

def pole (o : ℝ) (c : ℂ) (R : ℝ) :=
  triple (2-offset o c R) (o*c.re) (o*c.im)

def lift (o : ℝ) (z : ℂ) := stereo (o • z)

theorem pole_length (o : ℝ) (c : ℂ) (R : ℝ) :
    ⟪pole o c R,pole o c R⟫ = (offset o c R)^2+(o*R)^2 := by
  rw [dot,vec3_dotProduct]
  change (2-offset o c R)*(2-offset o c R) + (o*c.re)*(o*c.re) + (o*c.im)*(o*c.im) = _
  simp only [offset,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem equation (o : ℝ) (c z : ℂ) (R : ℝ) :
    ⟪pole o c R,lift o z⟫ - offset o c R =
      (2*o^2/(4+‖o • z‖^2)) * (R^2-dist z c^2) := by
  rw [lift,stereo_inner,pole,triple_zero,triple_one,triple_two,dist_eq_norm]
  field_simp
  simp only [offset,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem inside (ho : 0 < o) (hR : 0 < R) :
    z ∈ ball c R ↔ offset o c R < ⟪pole o c R,lift o z⟫ := by
  rw [← sub_pos,equation o,mul_pos_iff_of_pos_left (by positivity),sub_pos,
    sq_lt_sq₀ dist_nonneg hR.le,mem_ball]

theorem on_circle (o : ℝ) (hz : z ∈ sphere c R) :
    ⟪pole o c R,lift o z⟫ = offset o c R := by
  rw [mem_sphere] at hz
  rw [← sub_eq_zero,equation o,hz,sub_self,mul_zero]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
