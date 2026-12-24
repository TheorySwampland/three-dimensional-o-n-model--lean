module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The box sums and their base-two logarithms in growth/budget.md (2).
The constant in the increment bound is uniform over both radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical (susceptibility slidingConstant)
open Budget (dyadicLog Growth)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem twoPoint_nonneg [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) (x : Site) :
    0 ≤ twoPoint ν x := ((state_of_free hν).point x).1

theorem one_le_boxSum [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) (n : ℕ) : 1 ≤ boxSum ν n :=
  Critical.one_le_susceptibility (twoPoint_nonneg hν) n

theorem boxSum_pos [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) (n : ℕ) : 0 < boxSum ν n :=
  zero_lt_one.trans_le (one_le_boxSum hν n)

theorem boxSum_mono [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) : Monotone (boxSum ν) :=
  Critical.susceptibility_mono (twoPoint_nonneg hν)

theorem boxSum_linear [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) (n : ℕ) :
    2 / (12 * Real.exp 2 * β) * n ≤ boxSum ν n :=
  (state_of_free hν).linear n

theorem boxSum_tendsto [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) :
    Tendsto (boxSum ν) atTop atTop := by
  have hb := beta_pos (β := β)
  exact tendsto_atTop_mono (boxSum_linear hν)
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))

theorem boxSum_scale [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    boxSum ν n / (n : ℝ)^2 ≤ slidingConstant * (boxSum ν m / (m : ℝ)^2) :=
  (state_of_free hν).scale m n hm hmn

theorem boxSum_quadratic [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) {n : ℕ} (hn : 0 < n) :
    boxSum ν n ≤ slidingConstant * boxSum ν 1 * (n : ℝ)^2 := by
  simpa using (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mp
    (boxSum_scale hν (m := 1) (by decide) hn)

theorem dyadic_bounds (h : PhaseDiagram.Threshold.BoundaryState β ν) :
    Monotone (dyadicLog (susceptibility ν)) ∧
      Growth (dyadicLog (susceptibility ν)) (Real.logb 2 slidingConstant) := by
  have hg := fun x => (h.point x).1
  have hp := Critical.susceptibility_pos hg
  exact ⟨Budget.dyadicLog_mono hp (Critical.susceptibility_mono hg),
    Budget.growth_dyadicLog hp Critical.slidingConstant_pos (fun m n => h.scale m n)⟩

theorem dyadic_growth (h : PhaseDiagram.Threshold.BoundaryState β ν) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ i j : ℕ, i ≤ j →
      0 ≤ dyadicLog (susceptibility ν) j - dyadicLog (susceptibility ν) i ∧
      dyadicLog (susceptibility ν) j - dyadicLog (susceptibility ν) i ≤
        2 * ((j : ℝ) - i) + C₀ := by
  obtain ⟨hm,hg⟩ := dyadic_bounds h
  exact ⟨_,hg.nonneg,fun _ _ hij => ⟨sub_nonneg.mpr (hm hij),hg hij⟩⟩

theorem growth_at_chi :
    Monotone (dyadicLog (boxSum (XY.freeState betaChi))) ∧
      Growth (dyadicLog (boxSum (XY.freeState betaChi))) (Real.logb 2 slidingConstant) :=
  dyadic_bounds state_at_chi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
