module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Difference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Frequency

/-! The diagonal entries for the trace bound in continuity/quenched.md, line 65.
A point source has unit Fourier modulus, so the cost of its block average
is exactly the zero-mode-subtracted block Green energy. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open Infrared (frequencyCost)
open Periodic (blockAverage blockGreen)
open scoped Pointwise

variable {k : ℕ}

theorem frequencyCost_sub_le (v w : DyadicTorus k → ℝ) :
    frequencyCost (v - w) ≤ 2 * (frequencyCost v + frequencyCost w) := by
  unfold frequencyCost
  rw [← add_div, ← mul_div_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun χ hχ => ?_
  rw [← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (isingTorusCharacterDispersion_pos_of_ne_zero χ
    (Finset.mem_erase.mp hχ).1).le
  have hs : finiteTorusFourierCoeff (v - w) χ =
      finiteTorusFourierCoeff v χ - finiteTorusFourierCoeff w χ := by
    simp only [finiteTorusFourierCoeff, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
      Finset.sum_sub_distrib]
  simp only [hs, Complex.normSq_eq_norm_sq]
  rw [← parallelogram_law_with_norm ℝ]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem frequencyCost_blockAverage_single (A : Finset (DyadicTorus k)) (i : DyadicTorus k) :
    frequencyCost (blockAverage A (Pi.single i 1)) = blockGreen A := by
  have hs (χ : Periodic.Frequency k) :
      finiteTorusFourierCoeff (Pi.single i 1) χ = χ i := by
    rw [finiteTorusFourierCoeff, Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [Pi.single_eq_of_ne hxi]
    · simp
  rw [frequencyCost, blockGreen, finiteTorusBlockDifferenceAverage_zeroModeGreen,
    div_eq_inv_mul, one_div]
  simp only [Periodic.block_modeSquare, hs]
  simp only [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow, one_mul, div_eq_inv_mul]

theorem frequencyCost_blockDifference_single_le (A B : Finset (DyadicTorus k))
    (i : DyadicTorus k) :
    frequencyCost (blockDifference A B (Pi.single i 1)) ≤
      2 * (blockGreen (-A) + blockGreen (-B)) := by
  rw [← frequencyCost_blockAverage_single (-A) i, ← frequencyCost_blockAverage_single (-B) i]
  exact frequencyCost_sub_le _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
