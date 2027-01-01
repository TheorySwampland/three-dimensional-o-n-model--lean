module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Angular growth of an oriented marker in the underlying plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

variable {φ : ℝ}

theorem arc_value (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r)
    (φ χ b : ℝ) :
    area (P g r b φ-axis g r b) (P g r b (φ+χ)-axis g r b) = size g r b^2 * sin χ := by
  have hh := congrArg (fun x : ℝ => x^2) (ray_unit hp he)
  change ‖ray g r‖^2 = (1:ℝ)^2 at hh
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  simp only [P,add_sub_cancel_left,rotate,normal_eq,area,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,sin_add,cos_add]
  linear_combination (size g r b^2*sin χ)*hh +
    (size g r b^2*sin χ*(ray g r).re^2+size g r b^2*sin χ*(ray g r).im^2)*
      (sin_sq_add_cos_sq φ)

theorem arc_length (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r)
    (φ χ b : ℝ) : ‖P g r b (φ+χ)-P g r b φ‖ ≤ size g r b * |χ| := by
  have h₁ := size_pos hp b
  rw [P,P,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg h₁.le]
  apply mul_le_mul_of_nonneg_left _ h₁.le
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs,norm_sub_sq_real,rotate_unit hp he,
    rotate_unit hp he]
  have hi : ⟪rotate g r (φ+χ),rotate g r φ⟫ = cos χ := by
    have hn := normal_unit hp he
    have hv := ray_unit hp he
    simp only [rotate,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      normal_perp,show ⟪ray g r,normal g r⟫ = 0 from (real_inner_comm ..).trans (normal_perp g r),
      real_inner_self_eq_norm_sq,hn,hv,sin_add,cos_add]
    linear_combination cos χ*(sin_sq_add_cos_sq φ)
  rw [hi]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs : |sin (χ/2)| ≤ |χ/2|) 2
  rw [sq_abs,sq_abs] at hh
  have hl := Real.cos_two_mul' (χ/2)
  rw [two_mul,add_halves] at hl
  linarith only [hh,hl,sin_sq_add_cos_sq (χ/2)]

theorem small_arc (ho : o ∈ Icc (1:ℝ) 3) (hk : ‖k‖ ≤ 1/50)
    (hs : R ∈ Icc (2/25:ℝ) (51/100)) (hz : z ∈ sphere k R) : den o z ∈ Icc (4:ℝ) 7 := by
  have hv : ‖z‖ ≤ 53/100 := by
    rw [← dist_zero_right]
    refine (dist_triangle z k 0).trans ?_
    rw [mem_sphere] at hz
    rw [hz,dist_zero_right]
    linarith only [hs.2,hk]
  unfold den
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),?_⟩
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans ho.1)]
  linarith only [pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ho.1) (norm_nonneg _))
    (mul_le_mul ho.2 hv (norm_nonneg _) (by norm_num)) 2]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
