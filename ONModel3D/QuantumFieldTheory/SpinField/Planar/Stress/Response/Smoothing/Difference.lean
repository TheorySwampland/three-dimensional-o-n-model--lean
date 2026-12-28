module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average
public import Mathlib.Algebra.Group.ForwardDiff

/-! Uniform control of iterated finite differences, used to remove the
signed magnetic mollifier at seventh order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


section Difference

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

theorem derivative_difference (hf : Differentiable ℝ f) (z : E) (n : ℕ) (x : E) :
    HasFDerivAt ((fwdDiff z)^[n] f) ((fwdDiff z)^[n] (fderiv ℝ f) x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasFDerivAt
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((ih (x + z)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z)).sub (ih x)

/-- Uniform derivative control implies a bound on the finite difference
with constant one, in any direction. -/
theorem norm_difference (n : ℕ) (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (z x : E) :
    ‖(fwdDiff z)^[n] f x‖ ≤ C * ‖z‖ ^ n := by
  induction n generalizing F x with
  | zero => simpa only [norm_iteratedFDeriv_zero, Function.iterate_zero_apply, pow_zero,
      mul_one] using hC x
  | succ n ih =>
    have hd := derivative_difference (hf.differentiable (by simp)) z n
    have hb (y : E) : ‖fderiv ℝ ((fwdDiff z)^[n] f) y‖ ≤ C * ‖z‖ ^ n := by
      rw [(hd y).fderiv]
      apply ih (hf.fderiv_right (by simp))
      intro u
      rw [norm_iteratedFDeriv_fderiv]
      exact hC u
    have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hd y).differentiableAt) (fun y _ => hb y)
      (Set.mem_univ x) (Set.mem_univ (x + z))
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    rw [add_sub_cancel_left] at h
    exact h

end Difference

/-- Seven concentric rescalings, all with strictly positive radius. -/
def dilation (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)

theorem dilation_pos (k : ℕ) : 0 < dilation k := by unfold dilation; positivity

def weight (k : ℕ) : ℝ := (-1) ^ (7 - (k + 1)) * (Nat.choose 7 (k + 1) : ℝ)

theorem weighted_sum {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (x z : E) :
    (∑ k ∈ Finset.range 7, weight k * f (x + dilation k • z)) =
      f x + (fwdDiff z)^[7] f x := by
  conv_rhs => rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ']
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    zero_smul, add_zero, weight, dilation, Nat.cast_smul_eq_nsmul]
  ring

theorem weight_power {j : ℕ} (hj : j < 7) :
    (∑ k ∈ Finset.range 7, weight k * dilation k ^ j) = (0 : ℝ) ^ j := by
  have h := weighted_sum (fun t : ℝ => t ^ j) 0 1
  rw [fwdDiff_iter_pow_eq_zero_of_lt hj] at h
  simpa only [smul_eq_mul, mul_one, zero_add, Pi.zero_apply, add_zero] using h

theorem weight_sum : (∑ k ∈ Finset.range 7, weight k) = 1 := by
  simpa only [pow_zero, mul_one] using weight_power (show 0 < 7 by norm_num)

theorem weighted_error (f : RealTest) (x z : Point 2) :
    |(∑ k ∈ Finset.range 7, weight k * f (x + dilation k • z)) - f x| ≤
      SchwartzMap.seminorm ℝ 0 7 f * ‖z‖ ^ 7 := by
  rw [weighted_sum, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact norm_difference 7 (f.smooth _) (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 7) z x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
