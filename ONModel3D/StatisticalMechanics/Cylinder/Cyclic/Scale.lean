module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Difference
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Trace
import Mathlib.Tactic

/-! Removing the contraction normalization and retaining the exact number of transfer steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem normalized (hD : D.PosSemidef) :
    ∃ A : Matrix I I ℝ, A.PosSemidef ∧ ‖A‖ ≤ 1 ∧ D = ‖D‖ • A := by
  refine ⟨‖D‖⁻¹ • D, hD.smul (inv_nonneg.mpr (norm_nonneg _)), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖D‖ = 0
    · simp [h]
    · exact le_of_eq (inv_mul_cancel₀ h)
  · by_cases h : ‖D‖ = 0
    · rw [norm_eq_zero.mp h, smul_zero, smul_zero]
    · exact (smul_inv_smul₀ h D).symm

theorem difference_smul (c : ℝ) (D X : Matrix I I ℝ) (P k : ℕ) :
    difference (c • D) P k X = c ^ (2*P+k) • difference D P k X := by
  rw [difference, difference, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_pow, smul_pow, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul
    (c ^ (P+j.val)), ← pow_add, show P+j.val+(P+(k-j.val)) = 2*P+k by omega, smul_comm]

theorem difference_bound (hD : D.PosSemidef) (hP : 0 < P)
    (k : ℕ) (X : Matrix I I ℝ) (hX : ‖X‖ ≤ 1) :
    ‖difference D P k X‖ ≤ ‖D‖ ^ (2*P+k) * (2 * (k:ℝ) / P) ^ k := by
  obtain ⟨A, hA, hn, he⟩ := normalized hD
  conv_lhs => rw [he, difference_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((difference_le hA hn hP k X).trans ?_) (by positivity)
  exact mul_le_of_le_one_right (by positivity) hX

theorem single_bound (hD : D.PosSemidef) (hG : ‖D‖ ≤ ‖Q‖ ^ 2) (hU : ‖U‖ ≤ 1)
    (hP : 0 < P) (k q : ℕ) (X : Matrix I I ℝ) (hX : ‖X‖ ≤ 1) :
    ‖difference D P k X * (U ^ (3*P+k) * Q ^ (q-2*P))‖ ≤
      ‖Q‖ ^ (2*(2*P+k) + (q-2*P)) * (2 * (k:ℝ) / P) ^ k := by
  have hu : ‖U ^ (3*P+k)‖ ≤ 1 :=
    (pow_bound U _).trans (pow_le_one₀ (norm_nonneg _) hU)
  have hq : ‖U ^ (3*P+k) * Q ^ (q-2*P)‖ ≤ ‖Q‖ ^ (q-2*P) :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
      (pow_bound Q _))
  have hd : ‖D‖ ^ (2*P+k) ≤ ‖Q‖ ^ (2*(2*P+k)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hG _
  rw [pow_add ‖Q‖, mul_right_comm]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hq (norm_nonneg _) (by positivity))
  exact (difference_bound hD hP k X hX).trans (mul_le_mul_of_nonneg_right hd (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
