module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The one-site beta integral for vacuum loop deletion in
`ising-i/trace.md`. With `h + 1` exposed pairs, write the residual
squared radius as `p²` and normalize the resulting density to mass one.
The removed factorial stays in the weight of the exposed loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius

open MeasureTheory Set

private def kernel (h n : ℕ) (p : ℝ) : ℝ := p ^ (n+1) * (1 - p ^ 2) ^ h

private theorem continuous_kernel (h n : ℕ) : Continuous (kernel h n) := by
  unfold kernel
  fun_prop

private theorem derivative (h n : ℕ) (p : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n+2) * (1 - x ^ 2) ^ (h+1))
      (((n : ℝ) + 2 * ((h : ℝ) + 2)) * kernel (h+1) n p -
        2 * ((h : ℝ) + 1) * kernel h n p) p := by
  convert (hasDerivAt_pow (n+2) p).mul (((hasDerivAt_pow 2 p).const_sub 1).pow (h+1)) using 1
  unfold kernel
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
    show 2 - 1 = (1 : ℕ) by decide, pow_one, Nat.cast_succ, Pi.pow_apply]
  ring

private theorem recurrence (h n : ℕ) :
    ((n : ℝ) + 2 * ((h : ℝ) + 2)) * (∫ x in (0 : ℝ)..1, kernel (h+1) n x) =
      2 * ((h : ℝ) + 1) * ∫ x in (0 : ℝ)..1, kernel h n x := by
  have hi : Continuous (fun p => ((n : ℝ) + 2 * ((h : ℝ) + 2)) * kernel (h+1) n p) :=
    continuous_const.mul (continuous_kernel _ _)
  have hj : Continuous (fun p => 2 * ((h : ℝ) + 1) * kernel h n p) :=
    continuous_const.mul (continuous_kernel _ _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative h n x)
    ((hi.sub hj).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  exact sub_eq_zero.mp (by simpa using he)

private theorem beta_product (h n : ℕ) :
    2 * ((h : ℝ) + 1) * (∫ x in (0 : ℝ)..1, kernel h n x) =
      ∏ k ∈ Finset.range (h+1), 2 * ((k : ℝ) + 1) / (n + 2 * ((k : ℝ) + 1)) := by
  induction h with
  | zero =>
    simp only [kernel, pow_zero, mul_one, integral_pow, one_pow, Nat.cast_zero,
      Nat.cast_succ]
    norm_num
    ring
  | succ h ih =>
    rw [Finset.prod_range_succ, ← ih, ← recurrence h n, Nat.cast_succ]
    rw [show (h : ℝ) + 1 + 1 = h + 2 by ring]
    field_simp

/-- Density in the radius `p`, with `h+1` exposed pairs at the vertex. -/
def density (h : ℕ) (p : ℝ) : ℝ := 2 * ((h : ℝ) + 1) * p * (1 - p ^ 2) ^ h

theorem continuous_density (h : ℕ) : Continuous (density h) := by
  unfold density
  fun_prop

theorem density_nonneg (h : ℕ) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) : 0 ≤ density h p := by
  have hu := sub_nonneg.mpr (pow_le_one₀ hp.1.le hp.2 (n := 2))
  have ht := hp.1
  unfold density
  positivity

theorem density_moment (h n : ℕ) :
    (∫ x in Ioc (0 : ℝ) 1, density h x * x ^ n) =
      ∏ k ∈ Finset.range (h+1), 2 * ((k : ℝ) + 1) / (n + 2 * ((k : ℝ) + 1)) := by
  have he (x : ℝ) : density h x * x ^ n = 2 * ((h : ℝ) + 1) * kernel h n x := by
    unfold density kernel
    ring
  simp only [he, integral_const_mul]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact beta_product h n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius
end
