module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Binomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Head
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Tail

/-! The explicit uniform bound for every truncation in
ising-ii/random.md, lines 126–148. The lazy coefficients sum to at most
two for each return time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

theorem even_sum (m : ℕ) :
    (∑ j ∈ Finset.range m, moment (2*j)) ≤ 1.517281 := by
  have hh : (∑ j ∈ Finset.range 401, moment (2*j)) < 1.49308 := by
    simpa only [moment_even] using head_bound
  have hs : (∑ j ∈ Finset.range (max m 401), moment (2*j)) ≤ 1.517281 := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right m 401)]
    exact (add_le_add hh.le (moment_tail _)).trans_eq (by norm_num)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left m 401))
    (fun _ _ _ => moment_nonneg _)).trans hs

theorem moment_sum (m : ℕ) : (∑ j ∈ Finset.range m, moment j) ≤ 1.517281 := by
  have hs := even_sum m
  rw [← sum_even moment_odd] at hs
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show m ≤ 2*m by omega)) (fun _ _ _ => moment_nonneg _)).trans hs

theorem lazy_sum_le (m : ℕ) :
    (12:ℝ)⁻¹ * (∑ j ∈ Finset.range m, lazyMoment j) ≤ 1.517281 / 6 := by
  have h := (lazyMoment_sum moment_nonneg m).trans
    (mul_le_mul_of_nonneg_left (moment_sum m) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (12:ℝ)⁻¹)).trans_eq (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
