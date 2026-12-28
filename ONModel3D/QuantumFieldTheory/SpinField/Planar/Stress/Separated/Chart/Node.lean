module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Interpolate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Arithmetic interpolation on a line

The norm cost is exponential in the interpolation degree. Its base
depends only on the ratio between the evaluation distance and the
width of the interpolation interval.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Finset Polynomial
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
  (prod_distance factorial_cost)

/-- An arithmetic sequence of real nodes in the complex plane. -/
def node (u d : ℝ) (i : ℕ) : ℂ := ((u + (i : ℝ) * d : ℝ) : ℂ)

theorem node_injective (u : ℝ) {d : ℝ} (hd : 0 < d) : Function.Injective (node u d) := by
  intro i j h
  exact Nat.cast_injective (R := ℝ)
    (mul_right_cancel₀ hd.ne' (add_left_cancel (Complex.ofReal_injective h)))

/-- The cardinal interpolation polynomials evaluated at a point. -/
def weight (m : ℕ) (u d : ℝ) (z : ℂ) (i : ℕ) : ℂ :=
  (Lagrange.basis (range (m + 1)) (node u d) i).eval z

/-- The interpolant, taking its data from a function at the prescribed nodes. -/
def interpolate (m : ℕ) (u d : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range (m + 1), weight m u d z i * f (node u d i)

variable {m i : ℕ} {u d : ℝ} {z : ℂ}

theorem node_product (u : ℝ) (hd : 0 < d) (hi : i ≤ m) :
    (∏ j ∈ (range (m + 1)).erase i, ‖node u d i - node u d j‖) =
      (i.factorial : ℝ) * (m - i).factorial * d ^ m := by
  have he (j : ℕ) : ‖node u d i - node u d j‖ = |(i : ℝ) - j| * d := by
    rw [node, node, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hd]
  simp only [he, prod_mul_distrib, prod_const, prod_distance hi, card_erase_of_mem
    (mem_range.mpr (Nat.lt_succ_of_le hi)), card_range, Nat.succ_sub_one]

theorem weight_bound {A : ℝ} (hd : 0 < d)
    (hv : ∀ j ≤ m, ‖z - node u d j‖ ≤ A * m * d) (hi : i ≤ m) :
    ‖weight m u d z i‖ ≤
      (A ^ m * ((m : ℝ) ^ m / m.factorial)) * (m.choose i : ℝ) := by
  have hc : ((range (m + 1)).erase i).card = m := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)), card_range, Nat.succ_sub_one]
  have ht : (∏ j ∈ (range (m + 1)).erase i, ‖z - node u d j‖) ≤ (A * m * d) ^ m := by
    refine (prod_le_prod₀ (g := fun _ => A * m * d) (fun _ _ => norm_nonneg _)
      (fun j hj => hv _ (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj))))).trans_eq ?_
    rw [prod_const, hc]
  rw [weight, Lagrange.basis, eval_prod, norm_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, inv_mul_eq_div,
    norm_div, prod_div_distrib, node_product u hd hi]
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [Nat.cast_choose ℝ hi, mul_pow, mul_pow]
  field_simp

/-- Uniform estimate for the sum of absolute interpolation weights. -/
theorem sum_weight_bound {A : ℝ} (hA : 0 ≤ A) (hd : 0 < d)
    (hv : ∀ j ≤ m, ‖z - node u d j‖ ≤ A * m * d) :
    (∑ i ∈ range (m + 1), ‖weight m u d z i‖) ≤ (2 * A * Real.exp 1) ^ m := by
  refine (sum_le_sum fun i hi => weight_bound hd hv (Nat.le_of_lt_succ
    (mem_range.mp hi))).trans ?_
  rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factorial_cost m) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

theorem interpolate_eq (f : ℂ → ℂ) :
    interpolate m u d f z = (Lagrange.interpolate (range (m + 1)) (node u d)
      (f ∘ node u d)).eval z := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  exact sum_congr rfl (fun i _ => by rw [eval_mul, eval_C, mul_comm]; rfl)

/-- The operator reproduces all polynomials up to the indicated degree. -/
theorem interpolate_poly (u : ℝ) (hd : 0 < d) {P : ℂ[X]} (hP : P.natDegree ≤ m) (z : ℂ) :
    interpolate m u d (fun w => P.eval w) z = P.eval z := by
  have hdeg : P.degree < ((range (m + 1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  rw [interpolate_eq]
  exact congrArg (eval z)
    (Lagrange.eq_interpolate (node_injective u hd).injOn hdeg).symm

theorem interpolate_bound {f : ℂ → ℂ} {E B : ℝ}
    (hw : (∑ i ∈ range (m + 1), ‖weight m u d z i‖) ≤ B)
    (hE : 0 ≤ E) (hf : ∀ i ≤ m, ‖f (node u d i)‖ ≤ E) :
    ‖interpolate m u d f z‖ ≤ B * E := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw hE))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf i (Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _)

theorem interpolate_sub (m : ℕ) (u d : ℝ) (f g : ℂ → ℂ) (z : ℂ) :
    interpolate m u d f z - interpolate m u d g z =
      interpolate m u d (fun w => f w - g w) z := by
  simp only [interpolate, mul_sub, sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
