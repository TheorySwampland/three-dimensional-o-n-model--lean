module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarCovariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A stretched exponential of the distance is summable on the lattice, so a
kernel with this bound is a bounded quadratic form,
continuity/scalar-variance/projection.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField (OrderedPhase.finite_convolution_le)

/-- The kernel of the stretched exponential bound. -/
def stretched (c : ℝ) (z : Site) : ℝ := Real.exp (-(c * ‖z‖ ^ (1/4 : ℝ)))

theorem summable_stretched {c : ℝ} (hc : 0 < c) : Summable (stretched c) := by
  let M : ℝ := 8 * (1 + (16).factorial / c^16)
  refine ((Twist.summable_inv_four).mul_left M).of_nonneg_of_le (fun z => (Real.exp_pos _).le)
    fun z => ?_
  let s := ‖z‖ ^ (1/4 : ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg z) _
  have h4 : s^4 = ‖z‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
    norm_num
  have hw : 0 < Twist.weight z ^ 4 := pow_pos (Twist.weight_pos z) 4
  rw [← div_eq_mul_inv, le_div_iff₀ hw]
  have h1 : Twist.weight z ^ 4 ≤ 8 * (1 + s^16) := by
    have h := add_pow_le zero_le_one (norm_nonneg z) 4
    have h16 : ‖z‖^4 = s^16 := by rw [← h4, ← pow_mul]
    rw [one_pow, h16] at h
    exact h.trans (by norm_num)
  have h2 : s^16 * Real.exp (-(c*s)) ≤ (16).factorial / c^16 := by
    have h := Real.pow_div_factorial_le_exp (c*s) (mul_nonneg hc.le hs) 16
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc 16)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 16)), mul_pow] at h
    linarith only [h]
  have h3 : Real.exp (-(c*s)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hs))
  calc
    _ ≤ Real.exp (-(c*s)) * (8 * (1 + s^16)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 8 * (Real.exp (-(c*s)) + s^16 * Real.exp (-(c*s))) := by ring
    _ ≤ M := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (by norm_num)

theorem stretched_nonneg (c : ℝ) (z : Site) : 0 ≤ stretched c z := (Real.exp_pos _).le

theorem stretched_dist (c : ℝ) (x y : Site) :
    stretched c (y - x) = Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := by
  rw [stretched, dist_comm, dist_eq_norm]

/-- A kernel bounded by a stretched exponential is a bounded form. -/
theorem form_le {c : ℝ} (hc : 0 < c) {K : Site → Site → ℝ} {A : ℝ}
    (hK : ∀ x y, |K x y| ≤ A * Real.exp (-(c * dist x y ^ (1/4 : ℝ)))) (S : Finset Site)
    (b : Site → ℝ) : (∑ x ∈ S, ∑ y ∈ S, b x * b y * K x y) ≤
      A * (∑' z, stretched c z) * ∑ x ∈ S, (b x)^2 := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hK 0 0)) (Real.exp_pos _)
  have h := OrderedPhase.finite_convolution_le (summable_stretched hc) S fun x => |b x|
  simp only [sq_abs, abs_of_nonneg (stretched_nonneg c _)] at h
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hA)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, stretched_dist]
  exact (mul_le_mul_of_nonneg_left (hK x y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
