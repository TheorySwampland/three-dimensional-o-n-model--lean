module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Check
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpretation of the two integer coordinates in the ordered field
of real numbers. A strict comparison of squares is used only when the
coordinates have opposite signs. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

open Finset

noncomputable def value (p : ℤ × ℤ) : ℝ := p.1 + p.2 * Real.sqrt 2

theorem value_pos {p : ℤ × ℤ} (hp : positive p = true) : 0 < value p := by
  rcases p with ⟨x | x,y | y⟩
  · have h : 1 ≤ x+y := Nat.ble_eq.mp hp
    simp only [value, Int.ofNat_eq_natCast, Int.cast_natCast]
    rcases (show 0 < x ∨ 0 < y by omega) with h | h <;> positivity
  · have h : 2*(y+1)^2 < x^2 := Nat.ble_eq.mp hp
    simp only [value, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, neg_mul, ← sub_eq_add_neg]
    apply sub_pos.mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]
    exact_mod_cast h
  · have h : (x+1)^2 < 2*y^2 := Nat.ble_eq.mp hp
    simp only [value, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, neg_add_eq_sub]
    apply sub_pos.mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]
    exact_mod_cast h
  · cases hp

theorem total_value (f : ℕ → ℤ) (k : ℕ) :
    (total f k : ℝ) = ∑ j ∈ range k, (f j : ℝ) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, Int.cast_add, ih, sum_range_succ]

theorem splitSum_value (f : ℕ → ℤ) (k : ℕ) :
    value (splitSum f k) =
    ∑ j ∈ range k, (f j : ℝ) * (if j % 2 = 0 then 1 else Real.sqrt 2) := by
  induction k with
  | zero => simp [value, splitSum]
  | succ k ih =>
    rw [sum_range_succ, ← ih, splitSum]
    split <;> simp only [value, Int.cast_add] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
