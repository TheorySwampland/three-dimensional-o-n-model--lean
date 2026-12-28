module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A pointwise square-root bound with the first harmonic kept intact.
The density of the relative-angle templates is not bounded away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

private theorem zero_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (ρ - 1) ^ 2 ≤ 2 * (ρ + 1) * (Real.sqrt ρ - 1) ^ 2 := by
  have he : ρ - 1 = (Real.sqrt ρ + 1) * (Real.sqrt ρ - 1) := by
    nlinarith only [Real.sq_sqrt hρ]
  rw [he, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith only [Real.sq_sqrt hρ, sq_nonneg (Real.sqrt ρ - 1)]

private theorem sqrt_bound {q r ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ρ / 2 ≤ q) (hr : 1 / 2 ≤ r) :
    (ρ + 1) * (Real.sqrt q - Real.sqrt r) ^ 2 ≤ 2 * (q - r) ^ 2 := by
  have hq' : 0 ≤ q := by linarith
  have hr' : 0 ≤ r := by linarith
  have he : q - r = (Real.sqrt q + Real.sqrt r) * (Real.sqrt q - Real.sqrt r) := by
    nlinarith only [Real.sq_sqrt hq', Real.sq_sqrt hr']
  rw [he, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith only [hq, hr, Real.sq_sqrt hq', Real.sq_sqrt hr',
    mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg r)]

private theorem triple (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  linarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- For each relative angle, charge the zero mode in square-root distance,
the first mode by its determinant and the tail by its second harmonic.
The only denominator is the square of the positive first harmonic. -/
theorem scalar_loss {q r ρ f t w d : ℝ} (hρ : 0 < ρ) (hr : 1 / 2 ≤ r)
    (ht : 0 < t) (hs : 2 * t + 4 * w ≤ 1 / 2)
    (hf : |f| ≤ ρ * t) (hu : |q - ρ - 2 * f| ≤ 4 * ρ * w)
    (hd : (t * (2 * f - (r - 1))) ^ 2 ≤ 4 * ρ * w * d) :
    (Real.sqrt q - Real.sqrt r) ^ 2 ≤
      12 * (Real.sqrt ρ - 1) ^ 2 + 24 * (w / t ^ 2) * d + 96 * w ^ 2 * ρ := by
  have hq : ρ / 2 ≤ q := by
    linarith only [(abs_le.mp hf).1, (abs_le.mp hu).1, mul_le_mul_of_nonneg_left hs hρ.le]
  have h₁ : (2 * f - (r - 1)) ^ 2 ≤ (ρ + 1) * (4 * (w / t ^ 2) * d) := by
    have h₀ : (2 * f - (r - 1)) ^ 2 ≤ ρ * (4 * (w / t ^ 2) * d) := by
      rw [mul_pow] at hd
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
      exact hd.trans_eq (by field_simp)
    have hn : 0 ≤ 4 * (w / t ^ 2) * d :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₀) hρ
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn)
  have h₂ : (q - ρ - 2 * f) ^ 2 ≤ (ρ + 1) * (16 * w ^ 2 * ρ) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at h
    linarith only [h, mul_nonneg hρ.le (sq_nonneg w)]
  refine le_of_mul_le_mul_left ((sqrt_bound hρ.le hq hr).trans ?_)
    (by positivity : 0 < ρ + 1)
  have h₃ := triple (ρ - 1) (2 * f - (r - 1)) (q - ρ - 2 * f)
  rw [show ρ - 1 + (2 * f - (r - 1)) + (q - ρ - 2 * f) = q - r by ring] at h₃
  linarith only [h₃, zero_sq hρ.le, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
