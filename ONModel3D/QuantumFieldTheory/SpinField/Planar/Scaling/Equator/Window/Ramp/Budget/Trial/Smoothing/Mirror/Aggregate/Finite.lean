module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Summing an error with separate costs at both ends and taking
the square root before summing over the observable family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]

theorem total {D : ℝ} {f u : I → ℝ} {g v : J → ℝ} {p : I → J → ℝ}
    (h : ∀ i j, |p i j - f i * g j| ≤ D * u i * v j) :
    |(∑ i, ∑ j, p i j) - (∑ i, f i) * (∑ j, g j)| ≤
      D * (∑ i, u i) * (∑ j, v j) := by
  rw [Finset.sum_mul,Finset.mul_sum _ _ D,Finset.sum_mul]
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)

theorem root {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) {p u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu' : ∑ i, u i ≤ 16) (hv' : ∑ i, v i ≤ 16)
    (h : ∀ i, |p i| ≤ C * L * u i * v i) :
    ∑ i, Real.sqrt |p i| ≤ 16 * Real.sqrt C * Real.sqrt L := by
  have hs : ∑ i, Real.sqrt (u i) * Real.sqrt (v i) ≤ 16 :=
    (Real.sum_sqrt_mul_sqrt_le Finset.univ hu hv).trans
      ((mul_le_mul (Real.sqrt_le_sqrt hu') (Real.sqrt_le_sqrt hv')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num)))
  calc
    _ ≤ ∑ i, Real.sqrt (C*L) * (Real.sqrt (u i) * Real.sqrt (v i)) := by
      refine Finset.sum_le_sum fun i _ => (Real.sqrt_le_sqrt (h i)).trans_eq ?_
      rw [mul_assoc, Real.sqrt_mul (mul_nonneg hC hL), Real.sqrt_mul (hu i)]
    _ ≤ Real.sqrt (C*L) * 16 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hC]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate
end
