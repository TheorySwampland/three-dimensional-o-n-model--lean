module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A marker on the supporting circle and its signed height above the diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C u φ h : ℝ} {X Y : ℝ → Set ℂ}

open Bow.Fan (Steady)
open scoped RealInnerProductSpace

def ray (g : Chart) (r : ℝ) := (g.radius r)⁻¹ • (g.start r - g.center r)

def rotate (g : Chart) (r φ : ℝ) := cos φ • ray g r + sin φ • normal g r

def P (g : Chart) (r b φ : ℝ) := axis g r b + size g r b • rotate g r φ

theorem normal_eq (g : Chart) (r : ℝ) : normal g r = Complex.I * ray g r := by
  rw [normal,ray,mul_smul_comm]

theorem ray_unit (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r) :
    ‖ray g r‖ = 1 := by
  simpa only [normal_eq,Complex.norm_mul,Complex.norm_I,one_mul] using normal_unit hp he

theorem normal_perp (g : Chart) (r : ℝ) : ⟪normal g r,ray g r⟫ = 0 := by
  rw [normal_eq,real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.re_eq_complex_re]
  simp only [Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im]
  ring

theorem rotate_unit (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r)
    (φ : ℝ) : ‖rotate g r φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [rotate,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm,normal_perp,norm_smul,norm_smul,normal_unit hp he,ray_unit hp he,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith only [sin_sq_add_cos_sq φ]

theorem P_edge (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r)
    (b φ : ℝ) : P g r b φ ∈ sphere (axis g r b) (size g r b) := by
  rw [mem_sphere,P,dist_eq_norm,add_sub_cancel_left,norm_smul,rotate_unit hp he,
    Real.norm_of_nonneg (size_pos hp b).le,mul_one]

theorem P_height (hp : 0 < g.radius r) (he : dist (g.start r) (g.center r) = g.radius r)
    (b φ : ℝ) : ⟪normal g r,P g r b φ - g.center r⟫ = b + size g r b * sin φ := by
  rw [P,axis,add_assoc,add_sub_cancel_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,rotate,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    normal_perp,real_inner_self_eq_norm_sq,normal_unit hp he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
