module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform constants for one fixed scalar trial. The common
approximation error of the four input paths can be chosen after
these constants and before the position on either edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Set Half
open scoped ComplexConjugate

variable {ε : ℝ}

private theorem bilinear {u v : ℝ} (hu : |u| ≤ ε) (hv : |v| ≤ ε) (x y : ℝ) :
    |u * x + v * y| ≤ ε * (|x| + |y|) := by
  rw [mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

namespace Param
variable (a : Param)

def centerPrice :=
  ∑ k : Index, (|deriv (a.pair k) 0| + |a.pair k 0|)

def edgePrice (u : ℝ) :=
  (∑ k : Index, (|remainder (a.pair k) u| +
    |deriv (a.pair k) 0 + u * remainder (a.pair k) u|)) + size (a.scalar u)

theorem drift_le (J : Jet ε) : |a.drift J| ≤ ε * a.centerPrice := by
  rw [drift, centerPrice, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    bilinear (J.small k) (J.slope k) _ _)

theorem evaluated (J : Jet ε) (u : ℝ) :
    J.error u (a.scalar u) + ε * u^2 * size (a.scalar u) ≤
      a.drift J * u + ε * a.edgePrice u * u^2 := by
  rw [a.error_eq, edgePrice, mul_add, add_mul, ← add_assoc, mul_right_comm ε]
  refine add_le_add ?_ le_rfl
  apply add_le_add le_rfl
  rw [Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ =>
    (le_abs_self _).trans (bilinear (J.small k) (J.slope k) _ _)) (sq_nonneg _)

theorem price_continuous : ContinuousOn a.edgePrice (Icc (-1) 1) := by
  have hr (k) : ContinuousOn (remainder (a.pair k)) (Icc (-1) 1) :=
    remainder_continuous (a.pair_smooth k).continuous.continuousOn (a.pair_smooth k).contDiffAt
  have hw (i) : Continuous (fun u : ℝ => a.scalar u i) :=
    (a.diff i).continuous.comp Complex.continuous_ofReal
  unfold edgePrice size
  exact (continuousOn_finsetSum _ fun k _ => (hr k).abs.add
    (continuousOn_const.add (continuousOn_id.mul (hr k))).abs).add
    (continuousOn_finsetSum _ fun i _ => ((hw i).norm.pow 2).continuousOn)

theorem uniform : ∃ B : ℝ, 0 < B ∧ a.centerPrice ≤ B ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, a.edgePrice u ≤ B) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, size (a.scalar (conj (rim r))) ≤ B := by
  have hu : Continuous (fun r => size (a.scalar (conj (rim r)))) :=
    continuous_finsetSum _ fun i _ => ((a.diff i).continuous.comp
      (Complex.continuous_conj.comp continuous_rim)).norm.pow 2
  obtain ⟨C, hc⟩ := isCompact_Icc.bddAbove_image a.price_continuous
  obtain ⟨D, hd⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hu.continuousOn
  let B := max 1 (max a.centerPrice (max C D))
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  refine ⟨B, hB, le_max_of_le_right (le_max_left _ _), fun _ hu => ?_, fun _ hr => ?_⟩
  · exact (hc (mem_image_of_mem _ hu)).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  exact (hd (mem_image_of_mem _ hr)).trans
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end Param
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
