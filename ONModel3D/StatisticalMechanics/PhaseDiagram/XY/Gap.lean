module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Uniform control of the change of the partition ratios by the original
bond gaps. Constants depend only on the size of the perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {A d : E → ℝ}

def gap (q : E → Charge I) (A : E → ℝ) (v : E → Circle) (e : E) : ℝ :=
  angleAverage q A 1 (realTest (q e) 1) - angleAverage q A v (realTest (q e) (v e))

theorem gap_nonneg (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (v : E → Circle) (e : E) :
    0 ≤ gap q A v e :=
  sub_nonneg.mpr (comparison q hA (fun _ => le_rfl) v (q e) (v e))

theorem gap_mul_partition (q : E → Charge I) (A : E → ℝ) (v : E → Circle) (e : E) :
    gap q A v e * (partition q A 1 * partition q A v) = pairedGap q A v (q e) (v e) := by
  rw [gap,angleAverage,angleAverage,pairedGap,sub_mul,← mul_assoc,div_mul_cancel₀ _
    (partition_pos _ _ _).ne',mul_comm (partition q A 1),← mul_assoc,div_mul_cancel₀ _
    (partition_pos _ _ _).ne']

theorem partition_le_exp (q : E → Charge I) (A : E → ℝ) (hd : ∀ e, 0 ≤ d e)
    (v : E → Circle) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    partition q A v ≤ Real.exp (∑ e, d e) * partition q (decrease A d t) v := by
  have h := (partition_bounds q A hd v ht).1
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h

theorem gap_le (q : E → Charge I) (hd : ∀ e, 0 ≤ d e) (ha : ∀ e, d e ≤ A e)
    (v : E → Circle) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (e : E) :
    gap q (decrease A d t) v e ≤ Real.exp (2 * ∑ i, d i) * gap q A v e := by
  let B := decrease A d t
  have h := decrease_mem hd ha ht
  have hp : partition q A 1 * partition q A v ≤
      Real.exp (2 * ∑ i, d i) * (partition q B 1 * partition q B v) := by
    rw [two_mul,Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul (partition_le_exp q A hd 1 ht) (partition_le_exp q A hd v ht)
      (partition_pos _ _ _).le (mul_nonneg (Real.exp_pos _).le (partition_pos _ _ _).le)
  apply le_of_mul_le_mul_right _ (mul_pos (partition_pos q B 1) (partition_pos q B v))
  rw [gap_mul_partition,mul_comm _ (gap q A v e),mul_assoc]
  exact (pairedGap_mono q (fun i => (h i).1) (fun i => (h i).2) v (q e) (v e)).trans
    ((gap_mul_partition q A v e).symm.trans_le
      (mul_le_mul_of_nonneg_left hp (gap_nonneg q (fun i => (hd i).trans (ha i)) v e)))

def logDifference (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (t : ℝ) : ℝ :=
  Real.log (partition q (decrease A d t) v) - Real.log (partition q (decrease A d t) 1)

theorem logDifference_deriv (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (t : ℝ) :
    HasDerivAt (logDifference q A d v) (∑ e, d e * gap q (decrease A d t) v e) t := by
  have h := (log_partition_deriv q A d v t).sub (log_partition_deriv q A d 1 t)
  simp only [gap,mul_sub,Finset.sum_sub_distrib]
  rw [neg_sub_neg] at h
  exact h

theorem logDifference_bound (q : E → Charge I) (hd : ∀ e, 0 ≤ d e) (ha : ∀ e, d e ≤ A e)
    (v : E → Circle) :
    |logDifference q A d v 1 - logDifference q A d v 0| ≤
      Real.exp (2 * ∑ i, d i) * ∑ e, d e * gap q A v e := by
  apply abs_sub_le_of_hasDerivAt_unit (logDifference_deriv q A d v)
  intro t ht
  have h := decrease_mem hd ha ht
  rw [abs_of_nonneg (Finset.sum_nonneg fun e _ =>
    mul_nonneg (hd e) (gap_nonneg q (fun i => (h i).1) v e)),Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (gap_le q hd ha v ht e) (hd e)

def partitionRatio (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) : ℝ :=
  partition q (decrease A d 1) v / partition q A v

theorem ratio_bound (q : E → Charge I) (hd : ∀ e, 0 ≤ d e) (ha : ∀ e, d e ≤ A e)
    (v : E → Circle) :
    |partitionRatio q A d v - partitionRatio q A d 1| ≤
      Real.exp (3 * ∑ i, d i) * ∑ e, d e * gap q A v e := by
  have hp (w) : 0 < partitionRatio q A d w := div_pos (partition_pos _ _ _) (partition_pos _ _ _)
  have hb (w) : partitionRatio q A d w ≤ Real.exp (∑ i, d i) :=
    (div_le_iff₀ (partition_pos _ _ _)).mpr
      (partition_bounds q A hd w (Set.right_mem_Icc.mpr zero_le_one)).2
  rw [show 3 * (∑ i, d i) = (∑ i, d i) + 2 * ∑ i, d i by ring,Real.exp_add,mul_assoc]
  apply abs_sub_le_of_log_bound (hp v) (hp 1) (hb v) (hb 1)
  have he : Real.log (partitionRatio q A d v) - Real.log (partitionRatio q A d 1) =
      logDifference q A d v 1 - logDifference q A d v 0 := by
    simp only [partitionRatio,logDifference,decrease_zero,Real.log_div
      (partition_pos _ _ _).ne' (partition_pos _ _ _).ne']
    ring
  rw [he]
  exact logDifference_bound q hd ha v

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
