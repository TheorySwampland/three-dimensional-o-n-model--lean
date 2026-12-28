module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Weighted

/-! Uniform estimates in the sampling seminorm for one differentiated
leg and for its spatial truncation error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical OrderedPhase.Wick
open StatisticalMechanics.Stiffness.Joint (coord coord_apply)

private theorem size_sum (f : Fin 3 → RealTest) :
    testSize (∑ i, f i) ≤ ∑ i, testSize (f i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact (map_add_le_add _ _ _).trans (add_le_add (map_add_le_add _ _ _) le_rfl)

variable (p : RealTest)

theorem stencil_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : Spacing, a.val ≤ 1 → testSize (stencil a p) ≤ D := by
  choose B hB hb using fun i : Fin 3 => weighted (axisDerivative i (coord i p)) 4
  refine ⟨∑ i, 2 ^ 4 * B i, Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (hB i), fun a ha => ?_⟩
  rw [stencil, map_neg_eq_map]
  exact (size_sum _).trans (Finset.sum_le_sum fun i _ =>
    central_size (coord i p) i (hB i) (hb i) a ha)

theorem stencil_diff (a s : Spacing) :
    stencil a (truncate s p) - stencil a p =
      -∑ i, central a i (truncate s (coord i p) - coord i p) := by
  rw [stencil, stencil, show ∀ A B : RealTest, -A - -B = -(A - B) by intros; abel,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ext x
  simp only [central, sub_apply, smul_apply, smul_eq_mul, shift_apply, coord_apply, truncate_apply]
  ring

theorem stencil_error : ∃ D : ℝ, 0 ≤ D ∧ ∀ a s : Spacing, a.val ≤ 1 →
    testSize (stencil a (truncate s p) - stencil a p) ≤ D * s.val := by
  choose B hB hb using fun i : Fin 3 => weighted_axis (coord i p) i
  refine ⟨∑ i, 2 ^ 4 * B i, Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (hB i), fun a s ha => ?_⟩
  rw [stencil_diff, map_neg_eq_map, Finset.sum_mul]
  refine (size_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact central_size _ i (mul_nonneg (hB i) s.property.le) (hb i s) a ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
