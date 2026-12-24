module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! Records from linear growth, as in infrared/scale.md (7).
In particular the exponent 5/6 in growth/stop.md is strictly below one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Budget (dyadicLog IsRecord)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : ℝ}

theorem dyadic_lower (hν : IsFreeBoundaryState β ν) (j : ℕ) :
    (j : ℝ) + Real.logb 2 (2 / (12 * Real.exp 2 * β)) ≤ dyadicLog (boxSum ν) j := by
  have hb := beta_pos (β := β)
  have hc : 0 < 2 / (12 * Real.exp 2 * β) := by positivity
  have h := Budget.dyadicLog_lower_of_rpow (X := boxSum ν) (q := 1) hc
    (fun n _ => by rw [Real.rpow_one]; exact boxSum_linear hν n) j
  rwa [one_mul,sub_neg_eq_add] at h

/-- Every sublinear tilt has arbitrarily late full-history records. -/
theorem frequently_record (hν : IsFreeBoundaryState β ν) (hp : p < 1) :
    ∃ᶠ j in atTop, IsRecord (dyadicLog (boxSum ν)) p j := by
  apply Budget.frequently_record_of_lower
    (C := -Real.logb 2 (2 / (12 * Real.exp 2 * β))) hp
  exact (Eventually.of_forall fun j => by
    rw [one_mul,sub_neg_eq_add]
    exact dyadic_lower hν j).frequently

variable (β) in
theorem boundary_five_sixths_record :
    ∃ᶠ j in atTop, IsRecord (dyadicLog (boxSum (XY.freeState β))) (5 / 6) j :=
  frequently_record free_boundary (by norm_num)

theorem frequently_five_sixths_record :
    ∃ᶠ j in atTop, IsRecord (dyadicLog (boxSum (XY.freeState betaChi))) (5 / 6) j :=
  boundary_five_sixths_record betaChi

/-- All inner integer radii are controlled at each chosen outer radius.
No bound between two arbitrary inner radii is required. -/
theorem boxSum_ratio_of_record (hν : IsFreeBoundaryState β ν)
    {j r : ℕ} (hj : IsRecord (dyadicLog (boxSum ν)) p j)
    (hp : 0 ≤ p) (hr : 0 < r) (hrj : r ≤ 2 ^ j) :
    boxSum ν r / boxSum ν (2 ^ j) ≤ (2 : ℝ)^p * ((r : ℝ) / 2^j)^p :=
  hj.ratio_le (boxSum_pos hν) (boxSum_mono hν) hp hr hrj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
