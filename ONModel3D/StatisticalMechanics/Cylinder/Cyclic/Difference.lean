module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Buffer
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Binomial
import Mathlib.Tactic

/-! Exponential-in-order control of the alternating insertion after two positive buffers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem norm_sign (n : ℕ) : ‖(-1 : ℝ) ^ n‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

theorem norm_coeff (k : ℕ) (j : Fin (k+1)) : ‖coeff k j‖ = k.choose j.val := by
  rw [coeff, norm_mul, norm_sign, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem sum_coeff (k : ℕ) : ∑ j : Fin (k+1), ‖coeff k j‖ = (2:ℝ) ^ k := by
  have h := Nat.sum_range_choose k
  rw [Finset.sum_range] at h
  simp only [norm_coeff, ← Nat.cast_sum, h, Nat.cast_pow, Nat.cast_ofNat]

theorem term_le (hD : D.PosSemidef) (hn : ‖D‖ ≤ 1) (hP : 0 < P)
    (k : ℕ) (j : Fin (k+1)) (X : Matrix I I ℝ) :
    ‖(D ^ P * (1-D) ^ j.val) * X * ((1-D) ^ (k-j.val) * D ^ P)‖ ≤
      (k / (P : ℝ)) ^ k * ‖X‖ := by
  have hj := Nat.le_of_lt_succ j.isLt
  have hs : k - j.val ≤ k := Nat.sub_le _ _
  calc
    _ ≤ ‖D ^ P * (1-D) ^ j.val‖ * ‖X‖ * ‖(1-D) ^ (k-j.val) * D ^ P‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (j.val / (P : ℝ)) ^ j.val * ‖X‖ * (((k - j.val : ℕ) : ℝ) / P) ^ (k-j.val) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (buffer_left hD hn hP _) (norm_nonneg _))
        (buffer_right hD hn hP _) (norm_nonneg _) (by positivity)
    _ ≤ (k / (P : ℝ)) ^ j.val * ‖X‖ * (k / (P : ℝ)) ^ (k-j.val) := by gcongr
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hj]

theorem difference_le (hD : D.PosSemidef) (hn : ‖D‖ ≤ 1) (hP : 0 < P)
    (k : ℕ) (X : Matrix I I ℝ) :
    ‖difference D P k X‖ ≤ (2 * (k : ℝ) / P) ^ k * ‖X‖ := by
  rw [difference_sub, norm_smul, norm_sign, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin (k+1), ‖coeff k j‖ * ((k / (P : ℝ)) ^ k * ‖X‖) := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (term_le hD hn hP k j X) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sum_coeff, ← mul_assoc, ← mul_pow, ← mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
