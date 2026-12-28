module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Peak
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Interpolation
import Mathlib.Tactic

/-! Summing squared Fourier comparisons after extending the finite spectrum by zero outside its fundamental box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real

theorem restricted_square (L : ℕ+) (r : ℕ) [NeZero r] (f : Frequency → ℝ) :
    HasSum (fun k => restricted L r f k ^ 2)
      (∑ p : Box L r, f (represent L r p)^2) := by
  have h : HasSum (restricted L r (fun k => f k ^ 2)) (∑ p : Box L r, f (represent L r p)^2) :=
    hasSum_subtype_iff_indicator.mp
      ((fundamentalEquiv L r).hasSum_iff.mp (hasSum_fintype (fun p => f (represent L r p)^2)))
  refine h.congr_fun fun k => ?_
  by_cases hk : fundamental L r k
  · rw [restricted_apply hk, restricted_apply hk]
  rw [restricted_zero hk, restricted_zero hk, sq, zero_mul]

theorem target_square (hr : 0 < r) (ht : 0 < t) (i : Fin N) :
    HasSum (fun k => target r t i k ^ 2) (if i = 0 then 0 else curvature r t) := by
  by_cases hi : i = 0
  · simp [target, hi]
  simp only [target, ite_eq_right hi]
  rw [← sum_propagator hr ht]
  exact (summable_propagator hr ht).hasSum

theorem target_total (N : ℕ+) (r : ℕ) (t : ℝ) :
    (∑ i : Fin N, if i = 0 then 0 else curvature r t) / 2 = d N * curvature r t := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N)), Finset.sum_congr rfl
    (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)]
  rw [ite_eq_left rfl, zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub N.pos, Nat.cast_one, d]
  ring

theorem comparison_sum {C : ℝ} (L : ℕ+) (r : ℕ) [NeZero r] (ht : 0 < t)
    (f : Fin N → Frequency → ℝ)
    (he : ∀ i k, |restricted L r (f i) k ^ 2 - target r t i k ^ 2| ≤ C * majorant k) :
    |(∑ i, ∑ p : Box L r, f i (represent L r p)^2) / 2 - d N * curvature r t| ≤
      (N.val:ℝ) * (C * ∑' k, majorant k) / 2 := by
  have h (i : Fin N) : |(∑ p : Box L r, f i (represent L r p)^2) -
      (if i = 0 then 0 else curvature r t)| ≤ C * ∑' k, majorant k := by
    rw [← Real.norm_eq_abs]
    refine ((restricted_square L r (f i)).sub (target_square (NeZero.pos r) ht i)).norm_le_of_bounded
      (summable_majorant.hasSum.mul_left C) fun k => ?_
    rw [Real.norm_eq_abs]
    exact he i k
  rw [← target_total, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
