module

public import Mathlib.Analysis.Complex.Exponential

/-! Multiply the factors at and above the current shell. The same
definition on the order dual measures the shells below it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell

variable {K : Type*} [Fintype K] [LinearOrder K] {m : K → ℝ} {T : ℝ}

def boost (m : K → ℝ) (i : K) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j => i ≤ j), (1 + 8 * m j)

theorem one_le_boost (hm : 0 ≤ m) (i : K) : 1 ≤ boost m i :=
  Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (hm j))

theorem boost_le (hm : 0 ≤ m) (hT : ∑ j, m j ≤ T) (i : K) :
    boost m i ≤ Real.exp (8 * T) := by
  have hn (j : K) : 0 ≤ 8 * m j := mul_nonneg (by norm_num) (hm j)
  refine (Real.prod_one_add_le_exp_sum _ hn).trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => hm j)).trans hT) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell
end
