module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Inverse

/-! A fixed increase of the order of the input estimate pays all moments of the formal logarithm needed by a separation step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset PowerSeries WordJet
open scoped Classical

variable {f g : Direction} {k n : ℕ}

theorem derivative_bound (f : Direction) (k : ℕ) :
    testNorm k 1 (derivative f) ≤ (k+1:ℝ) * testNorm (k+1) 1 f := by
  rw [norm_sum,norm_sum,sum_range_succ' (fun i => |coeff i f|) (k+1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
    (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1),mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr (mem_range_succ_iff.mp hi)) le_rfl)
    (abs_nonneg _)

def bill (k : ℕ) := 1 + ((k:ℝ)+1)^2 * 2^k
def order (k : ℕ) := (k+1) + (k+1)*k*k

theorem one_le_norm (hf : constantCoeff f = 1) (n : ℕ) : 1 ≤ testNorm n 1 f := by
  have ht := test_constant n 1 f
  rwa [coeff_zero_eq_constantCoeff_apply,hf,abs_one] at ht

theorem log_bound (hf : constantCoeff f = 1) (hk : k+1 ≤ n) :
    1 + testNorm k 1 (logarithm f) ≤ bill k * (testNorm n 1 f)^(k+1) := by
  have hh := one_le_norm hf n
  have hp : 0 ≤ testNorm n 1 f := zero_le_one.trans hh
  have h₁ := (inverse_bound hf k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (apply_nonneg _ _))
      (show 1 + testNorm k 1 f ≤ 2 * testNorm n 1 f by
        rw [two_mul]; exact add_le_add hh (norm_increase (by omega) f)) k) (by positivity))
  have h₂ := (derivative_bound f k).trans
    (mul_le_mul_of_nonneg_left (norm_increase hk f) (by positivity))
  have h₃ := (primitive_bound (f⁻¹ * derivative f) k).trans
    ((map_mul_le_mul (testNorm k 1) _ _).trans
      (mul_le_mul h₁ h₂ (apply_nonneg _ _) (by positivity)))
  unfold logarithm bill
  rw [add_mul,one_mul]
  refine add_le_add (one_le_pow₀ hh) (h₃.trans_eq ?_)
  rw [mul_pow,pow_succ]
  ring

theorem log_moment (hf : constantCoeff f = 1) (k : ℕ) :
    (1 + testNorm k 1 (logarithm f))^(k*(k*4)) ≤
      bill k ^ (k*(k*4)) * testNorm (order k) 1 f ^ (order k*4) := by
  have h := log_bound hf (Nat.le_add_right (k+1) ((k+1)*k*k))
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (apply_nonneg _ _)) h _).trans ?_
  rw [mul_pow,← pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_norm hf _) ?_)
    (by unfold bill; positivity)
  unfold order
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
