module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import Mathlib.Analysis.SpecificLimits.Normed

/-! Discard the constant and linear terms before applying the alternating
series bounds. Only the tail beginning at the quadratic term must decrease. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero

theorem tail {a : ℕ → ℝ} {s : ℝ} (ha : Antitone (fun k : ℕ => a (k+2)))
    (hs : HasSum (fun k => (-1:ℝ)^k * a k) s) :
    a 2 - a 3 ≤ s - (a 0 - a 1) ∧ s - (a 0 - a 1) ≤ a 2 := by
  have ht : HasSum (fun k => (-1:ℝ)^k * a (k+2)) (s - (a 0 - a 1)) := by
    simpa [Finset.sum_range_succ, pow_add, sub_eq_add_neg] using (hasSum_nat_add_iff' 2).mpr hs
  constructor
  · simpa [Finset.sum_range_succ, sub_eq_add_neg] using
      ha.alternating_series_le_tendsto ht.tendsto_sum_nat 1
  simpa [Finset.sum_range_succ] using ha.tendsto_le_alternating_series ht.tendsto_sum_nat 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero
