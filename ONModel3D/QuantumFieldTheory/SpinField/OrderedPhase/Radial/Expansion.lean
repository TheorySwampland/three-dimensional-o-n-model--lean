module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Tilted square and harmonic fourth moments from continuity/small.md,
lines 43–58 and embedding/association/harmonic.md, lines 27–58. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

variable {Ω : Type} {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {X Y T : Ω → ℝ} {N k c d : ℝ}

theorem Moments.tilted_mean (h : Moments E X Y T N k) (hcd : c^2 + d^2 = 1) :
    E (tilted X Y T c d) = c^2 * E (X^2) + (k-c^2) * E (Y^2) := by
  have hr : tilted X Y T c d =
      c^2 • (X^2) + (2*c*d) • (X*Y) + d^2 • (Y^2) + T := by
    funext s
    simp only [tilted, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hr]
  simp only [map_add, map_smul, h.xy, h.extra, smul_eq_mul, mul_zero, add_zero]
  rw [eq_sub_of_add_eq' hcd]
  ring

private theorem Moments.tilted_sq (h : Moments E X Y T N k) (hcd : c^2 + d^2 = 1) :
    E (tilted X Y T c d ^ 2) =
      (c^2)^2 * E (X^4) + 2*c^2*(k+2-3*c^2) * E (X^2*Y^2) +
        ((c^2)^2 + (k+2)*(k-2*c^2)/3) * E (Y^4) := by
  have hr : tilted X Y T c d ^ 2 =
      (c^2)^2 • (X^4) + (4*c^3*d) • (X^3*Y) + (6*c^2*d^2) • (X^2*Y^2) +
      (4*c*d^3) • (X*Y^3) + (d^2)^2 • (Y^4) + (2*c^2) • (T*X^2) +
      (4*c*d) • (T*(X*Y)) + (2*d^2) • (T*Y^2) + T^2 := by
    funext s
    simp only [tilted, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hr]
  simp only [map_add, map_smul, h.xxxy, h.xyyy, h.extra_sq, h.extra_xx, h.extra_xy,
    h.extra_yy, smul_eq_mul, mul_zero, add_zero]
  rw [eq_sub_of_add_eq' hcd]
  ring

theorem Moments.polynomial_eval (h : Moments E X Y T N k) (hN : 1 < N)
    (hcd : c^2 + d^2 = 1) :
    E (polynomial N k (tilted X Y T c d)) = a₄ E X Y * fourth N k (c^2) := by
  have hn₂ : N + 2 ≠ 0 := by linarith only [hN]
  have hn₄ : N + 4 ≠ 0 := by linarith only [hN]
  simp only [polynomial, a₄, map_add, map_sub, map_smul, smul_eq_mul, h.tilted_sq hcd,
    h.tilted_mean hcd, ← h.square, ← h.main, ← h.side, fourth, center]
  field_simp [hn₂, hn₄]
  ring

theorem Moments.tilted_eval (h : Moments E X Y T N k) (hN : 1 < N)
    (hcd : c^2 + d^2 = 1) (hz : E 1 = 0) :
    E (tilted X Y T c d) = ((N*c^2-k)/(N-1)) * E (X^2) := by
  rw [h.tilted_mean hcd, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hN.ne')]
  linear_combination (k - c^2) * (h.square.trans hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
