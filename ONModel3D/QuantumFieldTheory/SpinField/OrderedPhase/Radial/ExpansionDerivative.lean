module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mixed moments of a rotating projection, continuity/small.md,
lines 43–51 and embedding/association/harmonic.md, lines 27–53.
The extra directions contribute through their two even mixed moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

variable {Ω : Type} {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {X Y T : Ω → ℝ} {N k c d : ℝ}

theorem Moments.mixed_eval (h : Moments E X Y T N k) (c d : ℝ) :
    E (mixed X Y c d) = c * d * a₂ E X Y := by
  have he : mixed X Y c d = (c * d) • (X^2 - Y^2) + (d^2 - c^2) • (X * Y) := by
    funext s
    simp only [mixed, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [he, map_add, map_smul, map_smul, h.xy, smul_zero, add_zero, smul_eq_mul, a₂]

private theorem Moments.center_difference (h : Moments E X Y T N k) (hN : 1 < N) :
    center N k * (a₂ E X Y - a₄ E X Y) =
      (k + 2) * (E (X^2 * Y^2) - E (Y^4) / 3) := by
  have hn : 0 < N + 4 := by linarith only [hN]
  simp only [center, a₂, a₄, map_add, map_sub, map_smul, smul_eq_mul, ← h.main, ← h.side]
  field_simp
  ring

theorem Moments.mixed_tilted (h : Moments E X Y T N k) (hN : 1 < N)
    (hcd : c^2 + d^2 = 1) :
    E (mixed X Y c d * tilted X Y T c d) =
      c * d * ((c^2 - center N k) * a₄ E X Y + center N k * a₂ E X Y) := by
  have he : mixed X Y c d * tilted X Y T c d =
      (c*d) • (c^2 • (X^4) + (3*(d^2-c^2)) • (X^2 * Y^2) - d^2 • (Y^4) +
        (T * X^2 - T * Y^2)) +
      (3*c^2*d^2-c^4) • (X^3 * Y) + (d^4-3*c^2*d^2) • (X * Y^3) +
      (d^2-c^2) • (T * (X * Y)) := by
    funext s
    simp only [mixed, tilted, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hd : d^2 = 1 - c^2 := by linarith only [hcd]
  calc
    _ = c * d * (c^2 * a₄ E X Y + (k+2) * (E (X^2 * Y^2) - E (Y^4) / 3)) := by
      rw [he]
      simp only [a₄, map_add, map_sub, map_smul, smul_eq_mul, h.xxxy, h.xyyy,
        h.extra_xy, h.extra_xx, h.extra_yy, mul_zero, add_zero, hd]
      ring
    _ = _ := by rw [← h.center_difference hN]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
