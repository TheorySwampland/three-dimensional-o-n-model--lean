module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Tilt


import Mathlib.Tactic.Abel

/-! Retain a factor of the log error when estimating the truncated exponential. A bound for the whole weight would lose this factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

open Finset PowerSeries WordJet UniqueCFT.Report
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open scoped Classical
local notation "E₀" => Chain.Scale.Report.Gain.Carrier.Balance.expect

variable {A I Ω : Type} {N k r n : ℕ} {M D B : ℝ}

theorem small {f : Direction} (hf : constantCoeff f = 0) (k : ℕ) :
    testNorm k 1 (1 - Shield.tilt f) ≤
      (k:ℝ) * ((1 + testNorm k 1 f)^k * testNorm k 1 f) := by
  let P i := C (coeff (i+1) (PowerSeries.exp ℝ)) * f^i
  have ht : (∑ i ∈ range (k+1), C (coeff i (PowerSeries.exp ℝ)) * f ^ i) =
      (∑ i ∈ range k, P i) * f + 1 := by
    rw [sum_range_succ',pow_zero,mul_one,coeff_zero_eq_constantCoeff_apply,constantCoeff_exp,
      map_one,sum_mul]
    exact congrArg (· + 1) (sum_congr rfl fun _ _ => by rw [pow_succ,← mul_assoc])
  have he : testNorm k 1 (1-Shield.tilt f) = testNorm k 1 (-((∑ i ∈ range k, P i)*f)) := by
    rw [testNorm,radius_eq,radius_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [map_sub,Shield.tilt_coeff hf (mem_range_succ_iff.mp hj),ht,map_add,map_neg]
    congr 2
    abel
  have h₀ := apply_nonneg (testNorm k 1) f
  have hb (i : ℕ) (hi : i ∈ range k) :
      testNorm k 1 (P i) ≤ (1 + testNorm k 1 f)^k := by
    unfold P
    rw [test_scale]
    refine (mul_le_of_le_one_left (apply_nonneg _ _) (Shield.coeff_exp_bound _)).trans ?_
    have hp : testNorm k 1 (f ^ i) ≤ (1 + testNorm k 1 f)^i := by
      simpa only [prod_const,card_range] using WordJet.prod_le (test_one k 1).le (range i)
        (fun _ => f) (B := fun _ => 1 + testNorm k 1 f)
        (fun _ _ => le_add_of_nonneg_left zero_le_one)
    exact hp.trans (pow_le_pow_right₀ (le_add_of_nonneg_right h₀) (mem_range.mp hi).le)
  rw [he,map_neg_eq_map,← mul_assoc]
  refine (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_right ?_ h₀)
  refine (map_sum_le_sum _ _ _).trans ((sum_le_sum hb).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end
