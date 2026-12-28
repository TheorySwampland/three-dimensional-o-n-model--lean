module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dyadic moment estimate for one magnetic answer

Pairing opposite answers reduces the two-coordinate estimate to the
one-sign inequality. Squaring once doubles the moment and sends its
coefficient to one plus twice the former coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

/-- The one-sign coefficient at moment order `2^(r+1)`. -/
def coefficient (r : ℕ) : ℝ := 2 ^ (r+1) - 1

theorem coefficient_succ (r : ℕ) :
    coefficient (r+1) = 1 + 2 * coefficient r := by
  unfold coefficient
  rw [pow_succ _ (r+1)]
  ring

theorem coefficient_one_le (r : ℕ) : 1 ≤ coefficient r := by
  induction r with
  | zero => norm_num [coefficient]
  | succ r ih => rw [coefficient_succ]; linarith

theorem coefficient_pos (r : ℕ) : 0 < coefficient r :=
  zero_lt_one.trans_le (coefficient_one_le r)

theorem single (r : ℕ) (a b : ℝ) :
    ((a + b) ^ 2) ^ (2 ^ r) + ((a - b) ^ 2) ^ (2 ^ r) ≤
      2 * (a ^ 2 + coefficient r * b ^ 2) ^ (2 ^ r) := by
  induction r generalizing a b with
  | zero =>
    norm_num [coefficient]
    exact le_of_eq (by ring)
  | succ r ih =>
    have h := ih (a ^ 2 + b ^ 2) (2 * a * b)
    rw [show a ^ 2 + b ^ 2 + 2 * a * b = (a + b) ^ 2 by ring,
      show a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 by ring] at h
    rw [pow_succ' (2 : ℕ) r,pow_mul,pow_mul,pow_mul]
    refine h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have := coefficient_pos r; positivity) ?_ _) (by norm_num))
    rw [coefficient_succ]
    have hc := coefficient_pos r
    nlinarith [show 0 ≤ 4 * coefficient r * (1 + coefficient r) * b ^ 4 by positivity]

/-- Cost per coordinate for one fresh pair. -/
def price (r : ℕ) : ℝ := 2 * coefficient r

theorem price_pos (r : ℕ) : 0 < price r := mul_pos (by norm_num) (coefficient_pos r)

def affine (a b c : ℝ) (y : Relay.Bit) : ℝ :=
  a + (Relay.answer y 0 * b + Relay.answer y 1 * c)

theorem pair (r : ℕ) (a b c : ℝ) :
    (∫ y, (affine a b c y ^ 2) ^ (2 ^ r) ∂fair) ≤
      (a ^ 2 + price r * (b ^ 2 + c ^ 2)) ^ (2 ^ r) := by
  have h (t : ℝ) (ht : t ^ 2 ≤ 2 * (b ^ 2 + c ^ 2)) :
      ((a + t) ^ 2) ^ (2 ^ r) + ((a - t) ^ 2) ^ (2 ^ r) ≤
        2 * (a ^ 2 + price r * (b ^ 2 + c ^ 2)) ^ (2 ^ r) := by
    have hc := coefficient_pos r
    refine (single r a t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num))
    unfold price
    linarith [mul_le_mul_of_nonneg_left ht hc.le]
  have h₁ := h (b + c) (by nlinarith [sq_nonneg (b - c)])
  have h₂ := h (b - c) (by nlinarith [sq_nonneg (b + c)])
  rw [integral_fair,Relay.sum_bit]
  simp [affine,Relay.answer,Relay.sign]
  rw [show a + (-b + c) = a - (b - c) by ring,
    show a + (-b + -c) = a - (b + c) by ring,
    show a + (b + -c) = a + (b - c) by ring]
  linarith

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
