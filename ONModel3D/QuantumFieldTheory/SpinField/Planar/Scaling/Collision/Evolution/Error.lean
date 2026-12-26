module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
import Mathlib.Tactic.FieldSimp

/-! Both endpoint transfers have column sums bounded by 1 + 2|t|.
Thus at fixed total time the accumulated quadratic error decays like
the reciprocal of the number of steps, for either sign of the time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open scoped Topology

theorem cost_nonneg_at {ν : State} {z : UnitFn} {Γ : Ring.Gauge}
    (Q : BudgetAt ν z Γ) (A : Band) (d : ℕ) : 0 ≤ costAt Q A d := by
  have hp := Replica.Layer.penalty_nonneg d Q.total
  unfold costAt
  positivity

theorem cost_nonneg {ν : State} {z : UnitFn} {Δ : ℝ}
    (Q : Budget ν z Δ) (A : Band) (d : ℕ) : 0 ≤ cost Q A d :=
  cost_nonneg_at Q.general A d

theorem size_nonneg (v : ℝ × ℝ) : 0 ≤ size v := add_nonneg (abs_nonneg _) (abs_nonneg _)

variable {α : ℝ}

private theorem coordinate {x : ℝ} (hx : |x| ≤ 2) (t a b : ℝ) :
    |a + t * x * b| ≤ |a| + |t| * 2 * |b| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (abs_nonneg _)

private theorem advance_size (ha : 0 ≤ α) (hb : α ≤ 2) (e : Bool) (t : ℝ) (v : ℝ × ℝ) :
    size (advance e α t v) ≤ Real.exp (2 * |t|) * size v := by
  have hx : |xRate e α| ≤ 2 := by cases e <;> simp [xRate, abs_of_nonneg ha, hb]
  have hy : |yRate e α| ≤ 2 := by cases e <;> simp [yRate, abs_of_nonneg ha, hb]
  refine (add_le_add (coordinate hx t v.1 v.2) (coordinate hy t v.2 v.1)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (size_nonneg v))
  unfold size
  ring

theorem iterate_size (ha : 0 ≤ α) (hb : α ≤ 2) (e : Bool) (t : ℝ) (v : ℝ × ℝ) (n : ℕ) :
    size ((advance e α t)^[n] v) ≤ Real.exp (2 * (n : ℝ) * |t|) * size v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (advance_size ha hb e t _).trans
      ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
    ring_nf

def error (n : ℕ) (t : ℝ) (v : ℝ × ℝ) (E : ℝ) :=
  (n : ℝ) * (2 * (Real.exp (2 * (n : ℝ) * |t|) * size v)) * E

theorem error_nonneg (n : ℕ) (t : ℝ) (v : ℝ × ℝ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ error n t v E := by
  have hv := size_nonneg v
  unfold error
  positivity

theorem error_succ (ha : 0 ≤ α) (hb : α ≤ 2) (e : Bool) (t : ℝ) (v : ℝ × ℝ) (n : ℕ)
    {E : ℝ} (hE : 0 ≤ E) :
    error n t v E + 2 * size ((advance e α t)^[n] v) * E ≤ error (n+1) t v E := by
  have h : Real.exp (2 * (n : ℝ) * |t|) * size v ≤
      Real.exp (2 * (↑(n+1 : ℕ) : ℝ) * |t|) * size v := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (size_nonneg v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ n)) zero_le_two) (abs_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left h zero_le_two
  have h₂ := mul_le_mul_of_nonneg_left ((iterate_size ha hb e t v n).trans h) zero_le_two
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)) hE)
    (mul_le_mul_of_nonneg_right h₂ hE)).trans_eq ?_
  rw [error, Nat.cast_succ]
  ring

theorem error_limit (T C : ℝ) (v : ℝ × ℝ) :
    Tendsto (fun n : ℕ => error n (T / n) v (C * (T / n) ^ 2 + ((n : ℝ)⁻¹) ^ 2))
      atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat
    (2 * (Real.exp (2 * |T|) * size v) * (C * T ^ 2 + 1))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : 2 * (n : ℝ) * |T / n| = 2 * |T| := by
    rw [abs_div, Nat.abs_cast, mul_assoc, mul_div_cancel₀ _ hp.ne']
  rw [error, he]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end
