module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite reference records in longitudinal-zero/sparse.md, lines 62–72.
The weighted Cauchy inequality is applied after integrating the signals.
Two independent copies then give the four overlaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {I : Type*} [Fintype I]

theorem sum_overlap_difference (g A A' B B' : I → ℝ) :
    (∑ i, g i * (A i - A' i) * (B i - B' i)) =
      (∑ i, g i * A i * B i) - (∑ i, g i * A i * B' i) -
      (∑ i, g i * A' i * B i) + (∑ i, g i * A' i * B' i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {Ω : Type*}

private theorem overlap_eq_sum (g : I → ℝ) (U : Ω → ℝ) (L L' : Ω → I → ℝ) (z : Ω × Ω) :
    U z.1 * U z.2 * (∑ i, g i * (L z.1 i - L' z.1 i) * (L z.2 i - L' z.2 i)) =
      ∑ i, g i * ((U z.1 * (L z.1 i - L' z.1 i)) * (U z.2 * (L z.2 i - L' z.2 i))) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [MeasurableSpace Ω] (μ : Measure Ω) {U : Ω → ℝ} {L L' : Ω → I → ℝ}

theorem integrable_overlap_difference (g : I → ℝ)
    (hi : ∀ i, Integrable (fun x => U x * (L x i - L' x i)) μ) :
    Integrable (fun z => U z.1 * U z.2 *
      (∑ i, g i * (L z.1 i - L' z.1 i) * (L z.2 i - L' z.2 i))) (μ.prod μ) := by
  simp_rw [overlap_eq_sum g U L L']
  exact integrable_finsetSum _ fun i _ => ((hi i).mul_prod (hi i)).const_mul (g i)

variable [SFinite μ]

theorem integral_overlap_difference (g : I → ℝ)
    (hi : ∀ i, Integrable (fun x => U x * (L x i - L' x i)) μ) :
    (∫ z, U z.1 * U z.2 * (∑ i, g i * (L z.1 i - L' z.1 i) * (L z.2 i - L' z.2 i))
      ∂(μ.prod μ)) = ∑ i, g i * (∫ x, U x * (L x i - L' x i) ∂μ)^2 := by
  simp_rw [overlap_eq_sum g U L L']
  rw [integral_finsetSum _ fun i _ => ((hi i).mul_prod (hi i)).const_mul (g i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x => U x * (L x i - L' x i))
    (fun x => U x * (L x i - L' x i)), sq]

theorem integral_difference_sq_le {g h : I → ℝ} (hg : ∀ i, 0 ≤ g i) (hg1 : ∑ i, g i = 1)
    (hh : ∀ i, |h i| ≤ 1) (hi : ∀ i, Integrable (fun x => U x * (L x i - L' x i)) μ) :
    |∫ x, U x * (∑ i, g i * h i * (L x i - L' x i)) ∂μ|^2 ≤
      ∫ z, U z.1 * U z.2 * (∑ i, g i * (L z.1 i - L' z.1 i) * (L z.2 i - L' z.2 i))
        ∂(μ.prod μ) := by
  let V i := ∫ x, U x * (L x i - L' x i) ∂μ
  have he (x : Ω) : U x * (∑ i, g i * h i * (L x i - L' x i)) =
      ∑ i, g i * h i * (U x * (L x i - L' x i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [sq_abs, integral_overlap_difference μ g hi,
    integral_finsetSum _ fun i _ => (hi i).const_mul (g i * h i)]
  simp only [integral_const_mul]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => g i * h i * V i) (f := g) (g := fun i => g i * (V i)^2)
    (fun i _ => hg i) (fun i _ => mul_nonneg (hg i) (sq_nonneg _)) (fun i _ => by
      rw [show (g i * h i * V i)^2 = g i * (g i * (V i)^2) * (h i)^2 by ring]
      exact mul_le_of_le_one_right (mul_nonneg (hg i) (mul_nonneg (hg i) (sq_nonneg _)))
        ((sq_le_one_iff_abs_le_one _).mpr (hh i)))
  rw [hg1, one_mul] at hcs
  exact hcs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
