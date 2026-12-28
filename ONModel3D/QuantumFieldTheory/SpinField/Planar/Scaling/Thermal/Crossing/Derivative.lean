module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coordinate
import Mathlib.Tactic.IntervalCases

/-! The integer slope table and the jet recurrence compute ordinary
derivatives of the normalized radial legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset

set_option maxHeartbeats 4000000 in
private theorem slope_step {n : ℕ} (hn : n < 10) :
    (slope (n + 1) : ℝ) =
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (slope i : ℝ) *
        ∑ j ∈ range (n - i + 1), ((n - i).choose j : ℝ) *
          (slope j : ℝ) * (slope (n - i - j) : ℝ)) - 2 * slope n := by
  interval_cases n <;> norm_num [sum_range_succ, slope, Nat.choose]

/-- Leibniz's rule applied twice to the cubic differential equation for
the slope gives the finite table in the jet recurrence. -/
theorem speed_at_zero {n : ℕ} (hn : n ≤ 10) :
    iteratedDeriv n speed 0 = (slope n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [slope]
    | succ n =>
      have hs := (speed_smooth n).contDiffAt (x := (0 : ℝ))
      rw [iteratedDeriv_succ', speed_deriv,
        iteratedDeriv_fun_sub (hs.mul (hs.mul hs)) (contDiffAt_const.mul hs),
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hs (hs.mul hs),
        ih n (by omega) (by omega), slope_step (by omega)]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have ht := (speed_smooth (n - i)).contDiffAt (x := (0 : ℝ))
      rw [ih i hi' (by omega), iteratedDeriv_fun_mul ht ht]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [ih j (by omega) (by omega), ih (n - i - j) (by omega) (by omega)]

/-- A recurrence at any point on the real split axis. -/
theorem leg_step (Δ X t : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (leg Δ X) t =
      -2 * Δ * iteratedDeriv n (leg Δ X) t + Real.sqrt 2 * X *
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) * iteratedDeriv j speed t *
          iteratedDeriv (n - j) (leg Δ X) t := by
  have hs := (speed_smooth n).contDiffAt (x := t)
  have hl := (leg_smooth Δ X n).contDiffAt (x := t)
  rw [iteratedDeriv_succ', leg_deriv,
    iteratedDeriv_fun_add (contDiffAt_const.mul hl) (contDiffAt_const.mul (hs.mul hl)),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hs hl]

/-- Ordinary differentiation in `t` gives `Qₙ` directly, since the
logarithm of the odds is `4t`. -/
theorem leg_at_zero (Δ X : ℝ) {n : ℕ} (hn : n ≤ 11) :
    iteratedDeriv n (leg Δ X) 0 = jet Δ X n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [jet]
    | succ n =>
      rw [leg_step, jet, ih n (by omega) (by omega)]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [speed_at_zero (by omega), ih (n - j) (by omega) (by omega)]

/-- Continuity in the energy parameter for each differentiated leg. -/
theorem leg_continuous_energy (Δ t : ℝ) (n : ℕ) :
    Continuous (fun X => iteratedDeriv n (leg Δ X) t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [iteratedDeriv_zero, leg]; fun_prop
    | succ n =>
      simp_rw [leg_step]
      refine (continuous_const.mul (ih n (by omega))).add
        ((continuous_const.mul continuous_id).mul (continuous_finsetSum _ fun j _ => ?_))
      exact continuous_const.mul (ih (n - j) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
