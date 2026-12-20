module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first two moment identities leading to (8) in
longitudinal-zero/proof.md, lines 128–154. The odd mixed moments vanish
before simplification of the coefficients of the even terms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {Ω : Type} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X Y : Ω → ℝ) {c d : ℝ}

private theorem mixed_moment (c d : ℝ) (hxy : E (X * Y) = 0) :
    E ((d • X - c • Y) * (c • X + d • Y)) = c * d * E (X^2 - Y^2) := by
  have h : (d • X - c • Y) * (c • X + d • Y) =
      (c*d) • (X^2 - Y^2) + (d^2 - c^2) • (X * Y) := by
    funext s
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, map_add, map_smul, map_smul, hxy, smul_eq_mul, smul_zero, add_zero]

theorem rotation_moment_one (_hcd : c^2 + d^2 = 1) (hd : 0 < d)
    (hy : E Y = 0) (hxy : E (X * Y) = 0) :
    let U := c • X + d • Y
    let V := d • X - c • Y
    (-E (U^2) + 1 * E (V^2 * U^0) + (c/d) * E (V*U) =
      d^2/2 * (2 * E (X^2 - Y^2))) ∧ (1 * E (V * U^0) = d * E X) := by
  have h : (d • X - c • Y)^2 - (c • X + d • Y)^2 =
      (d^2-c^2) • (X^2 - Y^2) - (4*c*d) • (X*Y) := by
    funext s
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dsimp only
  constructor
  · rw [pow_zero, mul_one, one_mul, neg_add_eq_sub, ← map_sub, h, map_sub, map_smul, map_smul,
      hxy, smul_zero, sub_zero, smul_eq_mul, mixed_moment E X Y c d hxy]
    field_simp
    ring
  · rw [pow_zero, mul_one, one_mul, map_sub, map_smul, map_smul, hy, smul_zero, sub_zero,
      smul_eq_mul]

theorem rotation_moment_two (_hcd : c^2 + d^2 = 1) (hd : 0 < d)
    (hxy : E (X * Y) = 0) (hxxy : E (X^2 * Y) = 0) (hyyy : E (Y^3) = 0) :
    let U := c • X + d • Y
    let V := d • X - c • Y
    (-E (U^3) + 2 * E (V^2 * U) + (c/d) * E (V * U^2) =
      d^2/3 * (6 * (E (X^3) - 3 * E (X * Y^2)) * c)) ∧
      (2 * E (V*U) = d * (2 * E (X^2 - Y^2) * c)) := by
  let U := c • X + d • Y
  let V := d • X - c • Y
  have hu : U^3 = c^3 • (X^3) + (3*c^2*d) • (X^2 * Y) +
      (3*c*d^2) • (X * Y^2) + d^3 • (Y^3) := by
    funext s
    simp only [U, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hvv : V^2 * U = (c*d^2) • (X^3) + (d^3-2*c^2*d) • (X^2 * Y) +
      (c^3-2*c*d^2) • (X * Y^2) + (c^2*d) • (Y^3) := by
    funext s
    simp only [V, U, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hv : V * U^2 = (c^2*d) • (X^3) + (2*c*d^2-c^3) • (X^2 * Y) +
      (d^3-2*c^2*d) • (X * Y^2) - (c*d^2) • (Y^3) := by
    funext s
    simp only [V, U, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  constructor
  · rw [hu, hvv, hv]
    simp only [map_add, map_sub, map_smul, hxxy, hyyy, smul_eq_mul, mul_zero, add_zero, sub_zero]
    field_simp
    ring
  · rw [mixed_moment E X Y c d hxy]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
