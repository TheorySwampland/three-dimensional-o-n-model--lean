module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Record

/-! Removing a quarter-radius box at a 5/6 record leaves at least half
the susceptibility. This gives the first axial lower bound in the
fixed-multiple comparison of ratio/record.md. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Budget (dyadicLog IsRecord)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R j : ℕ}

theorem boxSum_quarter_le_half (hν : IsFreeBoundaryState β ν)
    (hj : IsRecord (dyadicLog (boxSum ν)) (5 / 6) (j+3)) :
    boxSum ν (2 * 2^j) ≤ boxSum ν (8 * 2^j) / 2 := by
  have h := hj (j+1) (by omega)
  push_cast at h
  have hstep : dyadicLog (boxSum ν) (j+1) + 1 ≤ dyadicLog (boxSum ν) (j+3) := by
    linarith only [h]
  rw [show 2 * 2^j = 2^(j+1) by ring,show 8 * 2^j = 2^(j+3) by ring,
    le_div_iff₀ (by norm_num)]
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (mul_pos (boxSum_pos hν _) (by norm_num)) (boxSum_pos hν _)).mp
  rw [Real.logb_mul (boxSum_pos hν _).ne' (by norm_num),Real.logb_self_eq_one (by norm_num)]
  exact hstep

/-- A lower bound on the fraction of mass in a shell gives a lower
bound at the inner axial point. -/
theorem axial_lower_of_shell (hν : IsFreeBoundaryState β ν)
    (hR : 0 < R) (hr : r ≤ R) {q : ℝ} (h : boxSum ν r ≤ q * boxSum ν R) :
    ((1 - q) / 27) * (boxSum ν R / (R : ℝ)^3) ≤ axial ν r := by
  have hcard : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    rw [Pressure.box_card]
    push_cast
    have hm : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact (pow_le_pow_left₀ (by positivity) (show 2 * (R : ℝ) + 1 ≤ 3 * R by linarith) 3).trans_eq
      (by ring)
  have hs := Finset.sum_sdiff (f := twoPoint ν) (Critical.Cut.box_subset hr)
  change ∑ x ∈ box R \ box r, twoPoint ν x + boxSum ν r = boxSum ν R at hs
  have ht : ∑ x ∈ box R \ box r, twoPoint ν x ≤ 27 * (R : ℝ)^3 * axial ν r := by
    refine (Finset.sum_le_card_nsmul _ _ (axial ν r) fun x hx =>
      twoPoint_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hcard)
      (axial_nonneg hν r)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h,hs,ht]

theorem axial_lower_of_half (hν : IsFreeBoundaryState β ν)
    (hR : 0 < R) (hr : r ≤ R) (h : boxSum ν r ≤ boxSum ν R / 2) :
    (1 / 54) * (boxSum ν R / (R : ℝ)^3) ≤ axial ν r := by
  rw [show (1 : ℝ) / 54 = (1 - 1/2) / 27 by norm_num]
  exact axial_lower_of_shell hν hR hr (by linarith only [h])

/-- Upper bound at a comparable inner radius, with no record assumption. -/
theorem axial_upper_of_le_mul (hν : IsFreeBoundaryState β ν)
    {M : ℕ} (hr : 0 < r) (hrR : r ≤ R) (h : R ≤ M * r) :
    axial ν r ≤ pointDecayConstant * (M : ℝ)^3 * (boxSum ν R / (R : ℝ)^3) := by
  have hR := hr.trans_le hrR
  have hc := pointDecayConstant_pos
  have hp := boxSum_pos hν R
  have hmul : (R : ℝ) ≤ M * (r : ℝ) := by exact_mod_cast h
  refine (axial_upper hν hr).trans ?_
  calc
    _ ≤ pointDecayConstant * boxSum ν R / (r : ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (boxSum_mono hν hrR) hc.le)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ pointDecayConstant * boxSum ν R * ((M : ℝ) * r)^3 := by gcongr
        _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
