module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The cubic profile in longitudinal-zero/proof.md (8), lines 128–154.
Expand the rotated readings pointwise, then use the vanishing of four
specified odd moments under the linear functional. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {Ω : Type} {c d : ℝ}

private theorem fourth_coefficients (A B C : ℝ) (hcd : c^2 + d^2 = 1) (hd : 0 < d) :
    -(c^4*A + 6*c^2*d^2*B + d^4*C) +
      3*(c^2*d^2*A + (c^4+d^4-4*c^2*d^2)*B + c^2*d^2*C) +
      c/d*(d*(c^3*A + 3*c*(d^2-c^2)*B - c*d^2*C)) =
    d^2/4 * (12*(A-6*B+C)*c^2 + 12*(B-C/3)) := by
  rw [← mul_assoc (c/d) d, div_mul_cancel₀ _ hd.ne']
  linear_combination d^2 * (3*B-C) * hcd

theorem rotation_moment_three (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X Y : Ω → ℝ)
    (hcd : c^2 + d^2 = 1) (hd : 0 < d) (hxxy : E (X^2 * Y) = 0)
    (hyyy : E (Y^3) = 0) (hxxxy : E (X^3 * Y) = 0) (hxyyy : E (X * Y^3) = 0) :
    let U := c • X + d • Y
    let V := d • X - c • Y
    (-E (U^4) + 3 * E (V^2 * U^2) + (c/d) * E (V * U^3) =
      d^2/4 * (12 * (E (X^4) - 6 * E (X^2 * Y^2) + E (Y^4)) * c^2 +
        12 * (E (X^2 * Y^2) - E (Y^4)/3))) ∧
    (3 * E (V * U^2) = d * (3 * (E (X^3) - 3 * E (X * Y^2)) * c^2 + 3 * E (X * Y^2))) := by
  intro U V
  constructor
  · have hu : U^4 =
        c^4 • X^4 + (6*c^2*d^2) • (X^2 * Y^2) + d^4 • Y^4 +
        (4*c^3*d) • (X^3 * Y) + (4*c*d^3) • (X * Y^3) := by
      funext x
      simp only [U, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hv : V^2 * U^2 =
        (c^2*d^2) • X^4 + (c^4+d^4-4*c^2*d^2) • (X^2 * Y^2) + (c^2*d^2) • Y^4 +
        (2*c*d*(d^2-c^2)) • (X^3 * Y) + (2*c*d*(c^2-d^2)) • (X * Y^3) := by
      funext x
      simp only [U, V, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hm : V * U^3 =
        d • (c^3 • X^4 + (3*c*(d^2-c^2)) • (X^2 * Y^2) - (c*d^2) • Y^4) +
        (3*c^2*d^2-c^4) • (X^3 * Y) + (d^4-3*c^2*d^2) • (X * Y^3) := by
      funext x
      simp only [U, V, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    simp only [hu, hv, hm, map_add, map_sub, map_smul, smul_eq_mul, hxxxy, hxyyy,
      mul_zero, add_zero]
    exact fourth_coefficients _ _ _ hcd hd
  · have hm : V * U^2 =
        (d*c^2) • X^3 + (d^3-2*c^2*d) • (X * Y^2) +
        (2*c*d^2-c^3) • (X^2 * Y) - (c*d^2) • Y^3 := by
      funext x
      simp only [U, V, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    simp only [hm, map_add, map_sub, map_smul, smul_eq_mul, hxxy, hyyy, mul_zero, add_zero,
      sub_zero]
    linear_combination 3 * d * E (X * Y^2) * hcd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
