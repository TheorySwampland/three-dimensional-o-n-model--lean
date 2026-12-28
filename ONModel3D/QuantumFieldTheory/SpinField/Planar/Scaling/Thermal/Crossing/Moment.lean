module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Angular
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases

/-! The angular moments used by the order-eleven test. The formulas are
checked by a polynomial identity for one spin step, not by assuming a
degree bound in spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset

/-- Moment of the Fourier index `l - 2i`. Only orders up to eleven
are used. -/
def moment (L : ℝ) : ℕ → ℝ
  | 0 => 1
  | 2 => (L + L ^ 2) / 2
  | 4 => (-2 * L + L ^ 2 + 6 * L ^ 3 + 3 * L ^ 4) / 8
  | 6 => (8 * L - 2 * L ^ 2 - 15 * L ^ 3 + 5 * L ^ 4 + 15 * L ^ 5 + 5 * L ^ 6) / 16
  | 8 => (-272 * L + 36 * L ^ 2 + 476 * L ^ 3 - 77 * L ^ 4 - 280 * L ^ 5 +
      70 * L ^ 6 + 140 * L ^ 7 + 35 * L ^ 8) / 128
  | 10 => (3968 * L - 304 * L ^ 2 - 6780 * L ^ 3 + 600 * L ^ 4 + 3675 * L ^ 5 -
      441 * L ^ 6 - 1050 * L ^ 7 + 210 * L ^ 8 + 315 * L ^ 9 + 63 * L ^ 10) / 256
  | _ => 0

private def forward (L : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (L + 1) * (1 + (-1 : ℝ) ^ (n - j))

private def shift (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (1 - (-1 : ℝ) ^ (n - j))

private theorem translate (L x : ℝ) (n : ℕ) :
    (L + 1 - x) * (x - 1) ^ n + (L + 1 + x) * (x + 1) ^ n =
      ∑ j ∈ range (n + 1), (forward L n j * x ^ j + shift n j * x ^ (j + 1)) := by
  rw [sub_eq_add_neg x 1, add_pow x (-1 : ℝ), add_pow x (1 : ℝ),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold forward shift
  ring

set_option maxHeartbeats 4000000 in
private theorem step (L : ℝ) (n : ℕ) (hn : n ≤ 11) :
    2 * (L + 1) * moment (L + 1) n =
      ∑ j ∈ range (n + 1), (forward L n j * moment L j + shift n j * moment L (j + 1)) := by
  interval_cases n <;>
    norm_num [forward, shift, sum_range_succ, moment, Nat.choose] <;> ring

/-- Exact angular moments, with no spin cutoff. -/
theorem angular_pow (l n : ℕ) (hn : n ≤ 11) :
    angular l (fun m => m ^ n) = moment l n := by
  induction l generalizing n with
  | zero =>
    interval_cases n <;> norm_num [angular, moment]
  | succ l ih =>
    apply mul_left_cancel₀ (by positivity : 2 * ((l : ℝ) + 1) ≠ 0)
    rw [angular_step, Nat.cast_succ, step _ n hn]
    simp only [translate, angular_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [angular_add, angular_mul, angular_mul, ih j (hj'.trans hn)]
    rcases hj'.eq_or_lt with rfl | hjlt
    · simp [shift]
    · rw [ih (j + 1) (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
