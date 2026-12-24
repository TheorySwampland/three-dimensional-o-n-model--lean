module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Step
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! The two kinds of endpoints in ratio/arm.md. Only the most recent
dyadic increment is used here. Its size need not be 5/6 and the
comparison constant may depend on this increment threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory
open ArmLoss (Good)
open Budget (dyadicLog)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ} {j : ℕ}

theorem boxSum_of_good (hν : IsFreeBoundaryState β ν)
    (hj : Good (dyadicLog (boxSum ν)) δ (j+1)) :
    boxSum ν (2^j) ≤ ((2 : ℝ)^δ)⁻¹ * boxSum ν (2^(j+1)) := by
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (mul_pos (boxSum_pos hν _) (by positivity)) (boxSum_pos hν _)).mp
  rw [Real.logb_mul (boxSum_pos hν _).ne' (by positivity),Real.logb_rpow (by norm_num) (by norm_num)]
  simpa only [Nat.add_sub_cancel,dyadicLog] using hj.2

/-- A single positive jump gives all fixed multiples, including the
first dyadic step where the quarter radius is not a lattice radius. -/
theorem axial_lower_good (hν : IsFreeBoundaryState β ν) (hδ : 0 < δ) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, Good (dyadicLog (boxSum ν)) δ j →
      c * boxDensity ν (2^j) ≤ axial ν (L * 2^j) := by
  have hC := pointDecayConstant_pos
  have ha : 0 < (1 - ((2 : ℝ)^δ)⁻¹) / 27 :=
    div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ))) (by norm_num)
  obtain ⟨c,hc,h⟩ := propagate_lower (axial_nonneg hν) (axial_antitone hν)
    (axial_logConvex hν) ha (b := pointDecayConstant * (4 : ℝ)^3) (by positivity) (L * 4)
  let d := axial ν (L * 2^1) / boxDensity ν (2^1)
  have hd : 0 < d := div_pos (axial_pos hν _) (boxDensity_pos hν (by decide))
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro j hj
  have hp : 0 < boxDensity ν (2^j) := boxDensity_pos hν (by positivity)
  have hpos := hj.1
  by_cases hj1 : j = 1
  · subst j
    exact (le_div_iff₀ hp).mp (min_le_right c d)
  obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
  have hu := axial_upper_of_le_mul hν (M := 4) (by positivity : 0 < 2^k)
    (show 2^k ≤ 4 * 2^k by omega) le_rfl
  have hl := axial_lower_of_shell hν (by positivity)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ (k+1))) (boxSum_of_good hν hj)
  have hr : (2 : ℕ)^(k+2) = 4 * 2^k := by ring
  rw [show (2 : ℕ)^(k+1) = 2 * 2^k by ring] at hl
  refine (mul_le_mul_of_nonneg_right (min_le_left c d) hp.le).trans ?_
  rw [hr,← mul_assoc]
  rw [hr] at hp hl
  exact h (2^k) _ hp (by simpa only [Nat.cast_ofNat,boxDensity] using hu) hl

theorem axial_lower_good_one (hν : IsFreeBoundaryState β ν) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, Good (dyadicLog (boxSum ν)) δ j →
      c * boxDensity ν (2^j) ≤ axial ν (2^j) := by
  simpa only [one_mul] using axial_lower_good hν hδ 1

/-- The visit coefficient cancels in the change of normalization.
The bound is uniform over all choices of P. -/
theorem compare (hν : IsFreeBoundaryState β ν) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Site → ℝ) (j : ℕ), Good (dyadicLog (boxSum ν)) δ j →
      axialLog ν P j - visitLog ν P j ≤ C := by
  obtain ⟨c,hc,h⟩ := axial_lower_good_one hν hδ
  refine ⟨max 0 (-Real.logb 2 c),le_max_left _ _,?_⟩
  intro P j hj
  rw [axialLog_eq,visitLog_eq,axialRatio,visitRatio]
  by_cases hP : P (Pi.single 0 (↑(2^j : ℕ) : ℤ)) = 0
  · rw [hP,zero_div,zero_div,sub_self]
    exact le_max_left _ _
  have hA := boxDensity_pos hν (by positivity : 0 < 2^j)
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hc hA) (h j hj)
  rw [Real.logb_mul hc.ne' hA.ne'] at hu
  rw [Real.logb_div hP (axial_pos hν _).ne',Real.logb_div hP hA.ne']
  exact (show _ ≤ -Real.logb 2 c by linarith only [hu]).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
