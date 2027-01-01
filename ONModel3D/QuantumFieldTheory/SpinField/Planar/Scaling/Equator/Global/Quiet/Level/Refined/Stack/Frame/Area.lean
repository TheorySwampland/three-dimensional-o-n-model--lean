module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Circle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Signed area of a short circular arc after stereographic projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

def area (x y : ℂ) := x.re*y.im-x.im*y.re

theorem area_bound (x y : ℂ) : |area x y| ≤ ‖x‖*‖y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,Complex.sq_norm,
    Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,area]
  linarith only [sq_nonneg (x.re*y.re+x.im*y.im)]

def den (o : ℝ) (x : ℂ) := 4+‖o • x‖^2

theorem projected (o R : ℝ) (k z w : ℂ) :
    den o z*den o w*⟪skew (pole o k R) (lift o z),lift o w⟫ =
      16*o^2*((2-offset o k R)*area z w+
        (1-o^2*‖w‖^2/4)*area k z-(1-o^2*‖z‖^2/4)*area k w) := by
  rw [den,den,lift,lift,stereo_inner,skew_zero,skew_one,skew_two]
  simp only [pole,triple_zero,triple_one,triple_two,stereo_zero,stereo_one,stereo_two,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,area]
  field_simp
  ring

private theorem radius_id (hz : z ∈ sphere k R) :
    ‖z‖^2 = R^2 - ‖k‖^2 + 2*(k.re*z.re+k.im*z.im) := by
  rw [mem_sphere,dist_eq_norm] at hz
  rw [← hz]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem signed_area (o : ℝ) (hz : z ∈ sphere k R) (hw : w ∈ sphere k R) :
    den o z*den o w*⟪skew (pole o k R) (lift o z),lift o w⟫ =
      16*o^2*((1+o^2*(‖k‖^2+R^2)/4)*area (z-k) (w-k)+
        o^2*R^2/2*area k (w-z)) := by
  rw [projected,radius_id hz,radius_id hw,offset]
  simp only [Complex.sq_norm,Complex.normSq_apply,area,Complex.sub_re,Complex.sub_im]
  ring

theorem lifted_distance (o : ℝ) (z w : ℂ) :
    den o z*den o w*‖lift o z-lift o w‖^2 = 16*o^2*‖z-w‖^2 := by
  rw [den,den,lift,lift,norm_sub_sq_real,stereo_unit,stereo_unit,stereo_inner,
    stereo_zero,stereo_one,stereo_two]
  field_simp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,Complex.sub_re,Complex.sub_im]
  ring

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
