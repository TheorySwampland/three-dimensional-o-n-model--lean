module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Point

/-! When one positive and one negative leg coincide, their contribution
to the Wick deficit is a product of ordinary correlations. Summing
these terms before applying Cauchy gives a lower bound inverse in the
box volume. In particular every finite historical minimum is positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold
open StatisticalMechanics.PhaseDiagram
open Charge (variance variance_pos gap)
open Charge.Lower (row cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : ℝ} [IsBoundaryPhase β]

private theorem diagonal (hν : IsFreeBoundaryState β ν) (x i j : Site) :
    Bridge.deficit ν x i x j = twoPoint ν (i-x) * twoPoint ν (j-x) := by
  have ht := (state_of_free hν).stationary
  have hf : Bridge.fourPoint ν x i x j = spinTwoPoint ν (j-i) := by
    rw [Bridge.fourPoint, ← integral_spin_inner_eq ht]
    simp only [mul_div_mul_left_eq_div,XY.inner_eq]
  rw [Bridge.deficit,hf,sub_self,spinTwoPoint_zero,one_mul,← neg_sub i x,spinTwoPoint_neg ht,
    twoPoint_eq]
  ring

theorem diagonal_cost (hν : IsFreeBoundaryState β ν) (R : ℕ) (x : Site) :
    cost ν R x x = row ν R x ^ 2 := by
  simp only [cost,diagonal hν,row,sq,Finset.sum_mul_sum]

theorem gap_volume (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    1 ≤ 2 * ((box R).card : ℝ) * gap ν R := by
  have hs : (∑ x ∈ box R, row ν R x ^ 2) ≤ 2 * variance ν R ^ 2 * gap ν R := by
    rw [← Charge.Lower.sum_cost hν]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← diagonal_cost hν]
    exact Finset.single_le_sum (fun y _ => Charge.Lower.cost_nonneg hν R x y) hx
  have hu : variance ν R ^ 2 ≤ (box R).card * ∑ x ∈ box R, row ν R x ^ 2 := by
    rw [← Charge.Lower.rows hν]
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (box R) (fun _ => (1 : ℝ)) (row ν R)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (variance_pos hν R))
  rw [one_mul]
  exact hu.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq (by ring))

theorem gap_pos (hν : IsFreeBoundaryState β ν) (R : ℕ) : 0 < gap ν R :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (gap_volume hν R)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
