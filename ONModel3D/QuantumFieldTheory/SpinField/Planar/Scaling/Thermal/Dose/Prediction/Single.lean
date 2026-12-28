module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Local
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! Uniform microscopic estimates for the true one-variable groups.
A singleton thermal label has no counterterm. The spin bound only
requires the diagonal contribution to the critical susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity boxDensity_pos one_le_boxSum)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
  (expo expo_insert expo_empty expo_cumulant wick wick_eq single Series moment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K n : ℕ} {x : Label n → LatticeBond} {a U : ℝ}

private theorem expo_one {I : Type} [DecidableEq I] (b : Series I ℝ) (i : I) :
    expo b {i} = b {i} := by
  have h := expo_insert b (notMem_empty i)
  rw [Series.mul_empty,expo_empty,mul_one,Series.slot_apply _ (notMem_empty _)] at h
  exact h

theorem corrected_one (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : Label n → LatticeBond)
    (i : Label n) (σ : SpinConfiguration 2) :
    corrected ν T M R K x {i} σ = thermal ν T M R (x i) σ := by
  have h : Cumulant.block ν T M R x {i} = 0 := by
    rw [← expo_one (Cumulant.block ν T M R x) i, Cumulant.block,expo_cumulant (mean_one ν)]
    simp [moment,thermal_center]
  rw [corrected,wick_eq,expo_one,Series.sub_apply]
  simp [single,truncate,Series.cut,h]

theorem group_one (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2)
    (i : Label n) (σ : SpinConfiguration 2) :
    group ν T M R K x flag j {i} σ =
      if heat i then thermal ν T M R (x i) σ else leg ν R flag j (x i) σ := by
  rw [group,filter_singleton,prod_singleton]
  by_cases h : heat i
  · simp only [ite_eq_left h,corrected_one,mul_one]
  · simp only [ite_eq_right h,corrected,wick,Series.mul_empty,expo_empty,prod_empty,one_mul,
      StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.power]

theorem thermal_bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ)
    (hT : 0 < T R) (e : LatticeBond) (σ : SpinConfiguration 2) :
    |thermal ν T M R e σ| ≤ 2 * (R : ℝ)^3 / T R := by
  have hb : |readings ν (bondValue 2 e)| ≤ 1 := by
    have hi := (bondValue 2 e).continuous.integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono hi.abs (integrable_const (1:ℝ))
      (fun σ => abs_bondValue_le e σ)
  have he : |readings ν (bondValue 2 e) - bondValue 2 e σ| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hb,abs_bondValue_le e σ])
  unfold thermal
  split
  · rw [abs_mul,abs_div,abs_of_pos hT,abs_of_nonneg
      (by positivity : 0 ≤ (R:ℝ)^3), mul_comm 2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hT.le) (by positivity)
  · rw [abs_zero]
    positivity

theorem leg_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (flag : Bool) (j : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) :
    |leg ν R flag j e σ| ≤ (R : ℝ)^2 := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hR)
  have hv : |(σ e.1).val j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (σ e.1).val j).trans_eq (norm_eq_of_mem_sphere (σ e.1))
  have hd := boxDensity_pos hν hR
  unfold leg
  split_ifs
  · rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hd),div_le_iff₀ (Real.sqrt_pos.mpr hd)]
    refine hv.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow,Real.sq_sqrt hd.le,one_pow,← pow_mul,boxDensity,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_boxSum hν R))
    rw [one_mul]
    exact pow_le_pow_right₀ hr (by norm_num)
  · have h : (R:ℝ) ≤ (box R).card := by
      rw [Pressure.box_card]
      exact_mod_cast ((by omega : R ≤ 2*R+1).trans (le_self_pow₀ (by omega) (by decide : 3 ≠ 0)))
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (zero_lt_one.trans_le (hr.trans h)),pow_succ]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [abs_zero]
    positivity

theorem mark_one (hR : 0 < R) (a : ℝ) : mark R a 1 = (R : ℝ)^a := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hR)
  rw [mark,height,div_one,max_eq_right (Real.log_nonneg hr),
    Real.rpow_def_of_pos (by positivity),mul_comm]

theorem single_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hT : 0 < T R) (ha : 2 ≤ a) (hU : 1 ≤ U) (hb : 2 * (R:ℝ)^3 / T R ≤ U * (R:ℝ)^a) :
    Single ν T M R K a U := by
  intro n x flag j i σ
  rw [group_one,mark_one hR]
  split_ifs
  · exact (thermal_bound ν M hT _ _).trans hb
  · refine (leg_bound hν hR flag j _ _).trans ?_
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le ?_ (by simpa using ha)).trans
      (le_mul_of_one_le_left (by positivity) hU)
    exact_mod_cast (show 1 ≤ R from hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
