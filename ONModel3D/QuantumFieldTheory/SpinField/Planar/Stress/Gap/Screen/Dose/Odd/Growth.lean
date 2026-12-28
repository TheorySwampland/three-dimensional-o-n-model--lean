module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Aligned

/-!
# Uniform power estimate in the radial integrals
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace


open Positive.Plane (field field_inner matrix)
open Predict (joined)

private theorem scalar (x : ℝ) (n : ℕ) :
    x^n ≤ (n.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [mul_comm, ← div_le_iff₀ hf]
  exact (div_le_div_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow x n)) hf.le).trans
    ((Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n).trans he)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
private theorem insert_leg (J : V → V → ℝ) (a q : V → ℝ) (n : ℕ) (z : V → SpinSpace 2) :
    (leg 0 q z)^n * Real.exp (Predict.action J (field a 0) z) ≤
      (n.factorial : ℝ) * (Real.exp (Predict.action J (field (a+q) 0) z) +
        Real.exp (Predict.action J (field (a-q) 0) z)) := by
  have h₁ : Predict.action J (field (a+q) 0) z =
      leg 0 q z + Predict.action J (field a 0) z := by
    simp only [Predict.action, field_inner, leg, Pi.add_apply, Pi.zero_apply, add_mul,
      zero_mul, add_zero, Finset.sum_add_distrib]
    ring
  have h₂ : Predict.action J (field (a-q) 0) z =
      -leg 0 q z + Predict.action J (field a 0) z := by
    simp only [Predict.action, field_inner, leg, Pi.sub_apply, Pi.zero_apply, sub_mul,
      zero_mul, add_zero, Finset.sum_sub_distrib]
    ring
  rw [h₁, h₂, Real.exp_add, Real.exp_add, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar _ _) (Real.exp_pos _).le

omit [DecidableEq V] in
private theorem shell_bound (J : V → V → ℝ) (a q : V → ℝ) (n : ℕ) (r : V → ℝ) :
    Predict.shell J (field a 0) (fun z => (leg 0 q z)^n) r ≤
      (n.factorial : ℝ) * (Predict.vacuum J (field (a+q) 0) r +
        Predict.vacuum J (field (a-q) 0) r) := by
  have hi (b : V → ℝ) := Predict.integrable_total (J := J) (h := field b 0)
    (f := fun _ => 1) continuous_const r
  unfold Predict.vacuum Predict.shell
  rw [← mul_add, mul_left_comm (n.factorial : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Predict.radius_nonneg _)
  rw [Predict.total, Predict.total, Predict.total, ← integral_add (hi _) (hi _), ← integral_const_mul]
  refine integral_mono (Predict.integrable_total ((continuous_leg ..).pow _) _)
    (((hi _).add (hi _)).const_mul _) fun σ => ?_
  simpa only [one_mul] using insert_leg J a q n (joined (r,σ))

theorem growth (x y : E → V) {L : E → ℝ} {a q : V → ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hq : 0 ≤ q) (n : ℕ) (r : V → ℝ) :
    Predict.shell (matrix x y L) (field a 0) (fun z => (leg 0 q z)^n) r ≤
      (2 * n.factorial : ℝ) * Predict.vacuum (matrix x y L) (field (a+q) 0) r := by
  refine (shell_bound _ _ _ _ _).trans ?_
  have he := negative_le x y hL ha hq r
  rw [mul_comm (2 : ℝ), mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
