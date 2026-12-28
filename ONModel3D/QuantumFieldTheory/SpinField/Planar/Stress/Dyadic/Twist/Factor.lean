module

public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The angular cost of a real Lee–Yang zero

With variable `t = 1 - cos θ`, every zero is real and at least two.
On each finite disk its canonical factor contributes between one and
two times its initial slope to the logarithmic cost at a quarter turn.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

private theorem log_ratio {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (b - a) * t ≤ log ((1 - a * t) / (1 - b * t)) ∧
    log ((1 - a * t) / (1 - b * t)) ≤ 2 * (b - a) * t := by
  have hbt : b * t ≤ 1 / 2 := mul_le_of_le_one_right (ha.trans hab) ht' |>.trans hb
  have h₁ : 0 < 1 - b * t := by linarith
  have h₂ : 0 < 1 - a * t := by linarith only [h₁, mul_le_mul_of_nonneg_right hab ht]
  have h₃ : 0 ≤ (b - a) * t := mul_nonneg (sub_nonneg.mpr hab) ht
  constructor
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos h₂ h₁))
    rw [inv_div, le_sub_comm, div_le_iff₀ h₂]
    linarith only [mul_nonneg h₃ (mul_nonneg ha ht)]
  · refine (log_le_sub_one_of_pos (div_pos h₂ h₁)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h₁]
    linarith only [mul_nonneg h₃ (sub_nonneg.mpr hbt)]

private theorem factor_log {x R t : ℝ} (hx : 2 ≤ x) (hR : x < R)
    (ht' : t ≤ 1) :
    log ‖Complex.canonicalFactor R x t‖ - log ‖Complex.canonicalFactor R x 0‖ =
      log ((1 - x / R ^ 2 * t) / (1 - 1 / x * t)) := by
  have hx' : 0 < x := by linarith
  have hR' := hx'.trans hR
  have h₁ : 0 < x - t := by linarith
  have h₂ : 0 < R ^ 2 - x * t := by
    nlinarith only [hx, hR, mul_le_of_le_one_right hx'.le ht', hx']
  have h₃ (u : ℝ) (hu : 0 < x - u) (hv : 0 < R ^ 2 - x * u) :
      ‖Complex.canonicalFactor R x u‖ = (R ^ 2 - x * u) / (R * (x - u)) := by
    rw [Complex.canonicalFactor_apply, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hv, abs_of_pos hR',
      abs_sub_comm, abs_of_pos hu]
  have h₄ : 0 < (R ^ 2 - x * 0) / (R * (x - 0)) := by simp; positivity
  rw [h₃ t h₁ h₂, ← Complex.ofReal_zero, h₃ 0 (by simpa) (by simp; positivity),
    ← log_div (div_pos h₂ (mul_pos hR' h₁)).ne' h₄.ne']
  congr 1
  field_simp
  ring

theorem factor_bound {x R t : ℝ} (hx : 2 ≤ x) (hR : x < R) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (log ‖Complex.canonicalFactor R x 1‖ - log ‖Complex.canonicalFactor R x 0‖) ≤
      2 * (log ‖Complex.canonicalFactor R x t‖ - log ‖Complex.canonicalFactor R x 0‖) := by
  have hx' : 0 < x := by linarith
  have hR' := hx'.trans hR
  have ha : 0 ≤ x / R ^ 2 := by positivity
  have hab : x / R ^ 2 ≤ 1 / x := by
    rw [div_le_div_iff₀ (by positivity) hx']
    nlinarith only [hx', hR]
  have hb : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hx
  have he := factor_log hx hR (t := 1) le_rfl
  rw [Complex.ofReal_one] at he
  rw [he, factor_log hx hR ht']
  exact (mul_le_mul_of_nonneg_left (log_ratio ha hab hb zero_le_one le_rfl).2 ht).trans
    ((by ring : t * (2 * (1 / x - x / R ^ 2) * 1) = 2 * ((1 / x - x / R ^ 2) * t)).trans_le
      (mul_le_mul_of_nonneg_left (log_ratio ha hab hb ht ht').1 zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
