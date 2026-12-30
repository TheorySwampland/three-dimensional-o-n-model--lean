module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the actual special conformal transformation to its unit
chart. This includes the moving probe, its cubic Jacobian and the
coefficient of the infinitesimal length variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open UniqueCFT (specialMap specialDenom sqLength sqLength_smul)

variable {s u : ℝ}

theorem physical_denominator (t : ℝ) (hs : 0 < s) (x z : Point 2) (u : ℝ) :
    specialDenom (u • b t s x) (chartScale t s x • z) = denominator (atPoint s x) z u := by
  have h := chartScale_pos t hs x
  rw [b_unit t hs, smul_smul, specialDenom, sqLength_smul, sqLength_smul, sqLength, sqLength,
    self_dot, self_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, denominator]
  field_simp
  ring

theorem physical_path (t : ℝ) (hs : 0 < s) (x z : Point 2) (u : ℝ) :
    specialMap (u • b t s x) (chartScale t s x • z) =
      chartScale t s x • path (atPoint s x) z u := by
  have h := chartScale_pos t hs x
  rw [specialMap, physical_denominator t hs, path, smul_comm (chartScale t s x), smul_add,
    b_unit t hs, sqLength_smul, sqLength, self_dot, smul_smul, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 3
  field_simp

theorem moving_path (t : ℝ) (hs : 0 < s) (x : Point 2) (u : ℝ) :
    specialMap (u • b t s x) (-exp (shiftTime t s x) • x) = moving t s x u := by
  rw [← initial t hs, physical_path t hs, path_self, quadratic_atPoint hs.le,
    smul_comm (chartScale t s x), initial t hs, exp_shiftTime t hs.le, smul_smul, moving, J]
  congr 1
  ring

theorem moving_denominator (t : ℝ) (hs : 0 < s) (x : Point 2) (u : ℝ) :
    specialDenom (u • b t s x) (-exp (shiftTime t s x) • x) = (1 + u * Q s x)^2 := by
  rw [← initial t hs, physical_denominator t hs, denominator_self, quadratic_atPoint hs.le]

theorem moving_jacobian (t : ℝ) (hs : 0 < s) (x : Point 2) (u : ℝ) :
    exp (6 * shiftTime t s x) *
      (specialDenom (u • b t s x) (-exp (shiftTime t s x) • x))⁻¹ ^ 3 =
        exp (6 * t) * J s x u ^ 6 := by
  have hp (y : ℝ) : exp (6 * y) = exp y ^ 6 := by
    exact Real.exp_ofNat_mul 6 y
  rw [moving_denominator t hs, hp, hp, exp_shiftTime t hs.le, J, div_eq_mul_inv, ← inv_pow]
  ring

theorem physical_velocity (t : ℝ) (hs : 0 < s) (x z : Point 2) (u : ℝ) :
    2 * (b t s x ⬝ᵥ specialMap (u • b t s x) (chartScale t s x • z)) =
      velocity 0 (atPoint s x) z u := by
  have h := chartScale_pos t hs x
  rw [physical_path t hs, b_unit t hs, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, velocity_zero]
  field_simp
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
