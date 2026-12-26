module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Planar

/-! At exponent four thirds the susceptibility grows fast enough to
put a five-quarters record in the last nine tenths of every long
dyadic history. The upper increment bound is used only from index zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian NonGaussian.Budget NonGaussian.Threshold Filter
open StatisticalMechanics (free_unique)
open StatisticalMechanics.Susceptibility

theorem locate {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    ∀ᶠ j : ℕ in atTop, ∃ i ≤ j, IsRecord (mass ν) (5/4) i ∧ (j : ℝ)/10 ≤ i := by
  obtain ⟨c,hc,hl⟩ := Moment.lower (4/3) (by norm_num) (by norm_num)
  have hlow (j : ℕ) : (4/3 : ℝ) * j - (-Real.logb 2 c) ≤ mass ν j := by
    rw [free_unique hν free_at_chi]
    exact dyadicLog_lower_of_rpow hc (fun n hn => hl n hn) j
  have hg : Budget.Growth (mass ν) (Real.logb 2 Critical.slidingConstant) :=
    (dyadic_bounds (state_of_free hν)).2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (120 * (mass ν 0 + Real.logb 2 Critical.slidingConstant - Real.logb 2 c)))] with j hj
  obtain ⟨i,_,hij,hi,hs⟩ := (record_zero (mass ν) (5/4)).select (Nat.zero_le j)
  refine ⟨i,hij,hi,?_⟩
  have hu := hg (Nat.zero_le i)
  rw [Nat.cast_zero] at hu
  linarith only [hlow j,hu,hs,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
