module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Realize
public import Mathlib.Analysis.Analytic.CPolynomialDef

/-! Write any finite coordinate series as its sum of ordered words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution

open Filter Finset MvPowerSeries
open UniqueCFT.Rigidity.Approx
open scoped Topology

variable {ι : Type} [Fintype ι]
    {p q : MvPowerSeries ι ℝ} {f g : (ι → ℝ) → ℝ}

variable [DecidableEq ι] (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {N : ℕ}

theorem homogeneous (n : ℕ) :
    (∑ d ∈ level ι n, monomial d (coeff d (taylor P))) =
    ∑ w : Fin n → ι, C (P n (letter w)) * ∏ i, MvPowerSeries.X (w i) := by
  refine Eq.trans ?_ (sum_taylor P (fun j => MvPowerSeries.X j : ι → MvPowerSeries ι ℝ)
    (level ι n) (fun _ => mem_level))
  refine sum_congr rfl fun d _ => ?_
  rw [monomial_eq',Finsupp.prod_of_support_subset d (subset_univ _) _ (by simp)]
  rfl

theorem finite_words (hP : ∀ n, N ≤ n → P n = 0) :
    taylor P = ∑ n ∈ range N, ∑ w : Fin n → ι,
      C (P n (letter w)) * ∏ i, MvPowerSeries.X (w i) := by
  simp_rw [← homogeneous P]
  ext d
  simp only [map_sum,coeff_monomial]
  by_cases h : d.degree < N
  · rw [sum_eq_single_of_mem d.degree (mem_range.mpr h),sum_eq_single_of_mem d
      (mem_level.mpr rfl),ite_eq_left rfl]
    · intro e _ he
      exact ite_eq_right (Ne.symm he)
    intro n _ hn
    exact sum_eq_zero fun e he => ite_eq_right (fun h' => hn ((mem_level.mp he).symm.trans
      (congrArg Finsupp.degree h'.symm)))
  rw [coeff_taylor P (d := d) rfl,hP d.degree (le_of_not_gt h)]
  simp only [_root_.zero_apply,sum_const_zero]
  symm
  apply sum_eq_zero
  intro n hn
  exact sum_eq_zero fun e he => ite_eq_right (fun h' => h (by
    rw [h',mem_level.mp he]
    exact mem_range.mp hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
