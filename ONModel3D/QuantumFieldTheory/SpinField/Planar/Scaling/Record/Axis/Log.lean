module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Planar

/-! Retain the logarithm of the folded-plate estimate through reciprocal
summation. This gives a single lower bound at exponent three halves
with a logarithmic denominator on all positive radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter MeasureTheory NonGaussian Threshold
open StatisticalMechanics.Susceptibility hiding boxSum
open Accumulate (rate)
open Moment (X)
open scoped Topology

private theorem rate_eq {r : ℕ} (hr : 1 ≤ r) :
    rate r = (2 + Real.log r) / Real.sqrt r / r := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [rate, div_div, Real.sqrt_eq_rpow]
  rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]

private theorem rate_tail {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    rate n ≤ (2 + Real.log r) / Real.sqrt r / n := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr (hr.trans hn)
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hr : (1 : ℝ) ≤ r)
  have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hn : (r : ℝ) ≤ n)
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt n / Real.sqrt r)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hq.le,
    Real.log_sqrt hp.le, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at ht
  rw [rate_eq (hr.trans hn)]
  refine div_le_div_of_nonneg_right ?_ hq.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht, mul_le_mul_of_nonneg_left hs hl]

private theorem reciprocal :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, (X (3*r))⁻¹ ≤ D * rate r := by
  obtain ⟨C,hC,h⟩ := Mask.envelope
  let K := max 1 (5832*C)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hu : Tendsto (fun r : ℕ => (X (3*r))⁻¹) atTop (𝓝 0) :=
    ((boxSum_tendsto free_at_chi).comp
      (tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n
        (by decide : 0 < 3)) tendsto_id)).inv_tendsto_atTop
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with r hm' hr
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hr : (1 : ℝ) ≤ r)
  have hd : 0 < K * ((2 + Real.log r) / Real.sqrt r) := by positivity
  rw [rate_eq hr, ← mul_div_assoc, mul_assoc]
  conv_rhs => arg 2; rw [← Real.rpow_one (r : ℝ)]
  refine Accumulate.telescope hu hd le_rfl hr fun n hn => ?_
  rw [Real.rpow_one, mul_div_assoc, show 3*(2*n) = 6*n by ring]
  have hn' := hr.trans hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_tail hr hn) hK.le)
  have hn₀ := Accumulate.rate_nonneg hn'
  rcases le_total 1 (Mask.amplitude n) with ha | ha
  · exact (Accumulate.large_step hn' ha).trans (le_mul_of_one_le_left hn₀ (le_max_left ..))
  exact (Accumulate.small_step hC hn' ha (hm n (hm'.trans hn))).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hn₀)

/-- The logarithm is uniform, including on a sequence of radii
chosen after observing the box sums. -/
theorem log_lower {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      c * (R : ℝ)^(3/2 : ℝ) ≤ (2 + Real.log R) * boxSum ν R := by
  obtain ⟨D,hD,h⟩ := reciprocal
  rw [moment_eq hν] at h
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hs := Critical.slidingConstant_pos
  let B := Critical.slidingConstant * 3^2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min (D * B)⁻¹ (((m : ℝ)+1)^(3/2 : ℝ))⁻¹,by positivity,fun R hR => ?_⟩
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hR : (1 : ℝ) ≤ R)
  rcases le_total m R with hR'|hR'
  · have he := hm R hR'
    rw [rate, ← mul_div_assoc, inv_le_iff_one_le_mul₀ (boxSum_pos hν _),
      div_mul_eq_mul_div, one_le_div (by positivity)] at he
    have hg := quadratic hν hR (show R ≤ 3*R by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hp.ne',
      div_le_iff₀ (boxSum_pos hν R)] at hg
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    exact he.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq
      (by unfold B; ring))
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    refine le_trans ?_ ((one_le_boxSum hν R).trans (le_mul_of_one_le_left
      (boxSum_pos hν R).le (by linarith only [hl])))
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact Real.rpow_le_rpow hp.le ((Nat.cast_le.mpr hR').trans
      (le_add_of_nonneg_right zero_le_one)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
