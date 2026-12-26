module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Model
import Mathlib.Tactic.FieldSimp

/-! The linear coefficient of each short factor contributes (d-j)/d.
Restoring the factorials of the physical entries contributes j+1
for each factor, giving the charge reduction in kelvin/descent.md (1). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial Stable

variable {d i j : ℕ} {F : Data Bool}

@[simp] theorem rate_zero (d : ℕ) : rate d 0 = 0 := by
  simp [rate]

theorem rate_symm (hi : i ≤ d+1) : rate d (d+1-i) = rate d i := by
  rw [rate, rate, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one, sub_sub_cancel, mul_comm]

theorem rate_one (hd : 0 < d) : rate d 1 = 1 := by
  rw [rate, Nat.cast_one, add_sub_cancel_right, one_mul, div_self]
  exact Nat.cast_ne_zero.mpr hd.ne'

theorem rate_two (hd : 0 < d) : rate d 2 = 2 * (1 - (d:ℝ)⁻¹) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  rw [rate, Nat.cast_two]
  field_simp
  ring

theorem rate_top (hd : 0 < d) : rate d d = 1 := by
  simpa only [Nat.add_sub_cancel] using (rate_symm (d := d) (i := 1) (by omega)).trans
    (rate_one hd)

theorem rate_penultimate (h₂ : 2 ≤ d) : rate d (d-1) = 2 * (1 - (d:ℝ)⁻¹) := by
  rw [show d - 1 = d + 1 - 2 by omega, rate_symm (by omega), rate_two (by omega)]

private theorem base_const (d m : ℕ) : (base d ^ m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [base]

private theorem base_linear (d m : ℕ) :
    (base d ^ m).coeff 1 = (m:ℝ) * (d:ℝ)⁻¹ := by
  have he : (derivative (base d ^ m)).coeff 0 = (m:ℝ) * (d:ℝ)⁻¹ := by
    rw [coeff_zero_eq_eval_zero, derivative_pow]
    simp [base]
  simpa [coeff_derivative] using he

theorem Model.single (h : Model d F) (hj : j < d) :
    entry F (j+1) 0 j 1 = rate d (j+1) * entry F j 0 j 0 := by
  have he := h.factor (m := 1) (n := 0) hj.le (by omega) (Nat.zero_le _)
  rw [base_linear, base_const, Nat.cast_sub hj.le] at he
  simp only [weight, Nat.add_zero, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_one] at he
  have hf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [(div_eq_iff (by positivity)).mp he, rate, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem Model.both (h : Model d F) (hj : j < d) :
    entry F (j+1) 1 (j+1) 1 = rate d (j+1)^2 * entry F j 0 j 0 := by
  have he := h.factor (m := 1) (n := 1) hj.le (by omega) (by omega)
  rw [base_linear, Nat.cast_sub hj.le] at he
  simp only [weight, Nat.add_zero, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_one] at he
  have hf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [(div_eq_iff (by positivity)).mp he, rate, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The reflected square of the difference from the predicted lower charge. -/
theorem Model.square (h : Model d F) (hj : j < d) :
    entry F (j+1) 1 (j+1) 1 - 2 * rate d (j+1) * entry F (j+1) 0 j 1 +
      rate d (j+1)^2 * entry F j 0 j 0 = 0 := by
  rw [h.both hj, h.single hj]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
