module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The successive logarithmic increments on the reciprocal dyadic grid
control the exponent of the box susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory NonGaussian
open NonGaussian.Budget (dyadicLog logb_two_pow)
open NonGaussian.Harmonic.Magnetic (mesh radius vanishing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing → ℝ} {Δ : ℝ}

private theorem log_slope_of_ratio {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 < u n)
    (hr : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 ((1 / 2 : ℝ) ^ Δ))) :
    Tendsto (fun n => Real.logb 2 (u n) / (n : ℝ)) atTop (𝓝 (-Δ)) := by
  let v (n : ℕ) := Real.logb 2 (u n)
  have hd : Tendsto (fun n => v (n + 1) - v n) atTop (𝓝 (-Δ)) := by
    have h := hr.logb (b := 2) (by positivity)
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num), one_div, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num), mul_neg_one] at h
    refine h.congr' ?_
    filter_upwards [hu, (tendsto_add_atTop_nat 1).eventually hu] with n hn hn'
    exact Real.logb_div hn'.ne' hn.ne'
  have h := hd.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (v 0))
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_range_sub]
  unfold v
  ring

/-- The box coefficient multiplies the lattice sum directly. Dividing it
by the cell volume gives the unit of the raw field. -/
private theorem log_varianceUnit (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    2 * Real.logb 2 (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
      (mesh n)).val = 3 * n - dyadicLog (boxSum ν) n := by
  let hg := (Mesh.input_of_free hν).positive.twoPoint_nonneg
  let z := varianceUnit ν hg (mesh n)
  have hz : 0 < z.val := z.property
  have hx := Threshold.boxSum_pos hν (2 ^ n)
  have he := cell_volume_mul_unit hg (mesh n)
  rw [radius] at he
  have h := amplitude_sq_mul hg (n := 2 ^ n) (by positivity)
  rw [← he, ← Threshold.boxSum_eq, Nat.cast_pow, Nat.cast_two] at h
  have hp : 0 < (mesh n).val := (mesh n).property
  have hl := congrArg (Real.logb 2) h
  rw [Real.logb_mul (pow_ne_zero _ (mul_pos (pow_pos hp _) hz).ne')
      (mul_pos (by positivity) hx).ne',
    Real.logb_pow, Real.logb_mul (pow_pos hp _).ne' hz.ne',
    Real.logb_mul (by positivity) hx.ne', Real.logb_pow, Real.logb_pow, Real.logb_one,
    show (mesh n).val = ((2 : ℝ) ^ n)⁻¹ from rfl,
    Real.logb_inv, logb_two_pow] at hl
  push_cast at hl
  unfold dyadicLog
  linarith only [hl]

private theorem bounded_log_slope {v : ℕ → ℝ} {L U : ℝ} (hL : 0 < L)
    (hv : ∀ᶠ n in atTop, L ≤ v n ∧ v n ≤ U) :
    Tendsto (fun n => Real.logb 2 (v n) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 L))
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 U)) ?_ ?_
  · filter_upwards [hv] with n hn
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two hL hn.1)
      (Nat.cast_nonneg _)
  · filter_upwards [hv] with n hn
    exact div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le one_lt_two (hL.trans_le hn.1) hn.2) (Nat.cast_nonneg _)

/-- A fixed dilation ratio, together with the two-sided variance comparison,
gives the asymptotic dyadic slope of the box susceptibility. -/
theorem dyadic_susceptibility_slope (hν : IsFreeBoundaryState betaChi ν)
    (hcomp : ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ a in (atBot : Filter Spacing),
      L ≤ (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val * b a ∧
      (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val * b a ≤ U)
    (hr : ∀ r : Spacing, Tendsto (fun a : Spacing =>
      b ⟨r.val * a.val, mul_pos r.property a.property⟩ / b a) atBot (𝓝 (r.val ^ Δ))) :
    Tendsto (fun n : ℕ => dyadicLog (boxSum ν) n / (n : ℝ)) atTop (𝓝 (3 - 2 * Δ)) := by
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  obtain ⟨L, U, hL, _, hc⟩ := hcomp
  have hm : Tendsto mesh atTop atBot := Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)
  have hp : ∀ᶠ n in atTop, 0 < b (mesh n) := by
    filter_upwards [hm.eventually hc] with n hn
    exact pos_of_mul_pos_right (hL.trans_le hn.1) (z (mesh n)).property.le
  have hratio : Tendsto (fun n => b (mesh (n + 1)) / b (mesh n)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ Δ)) := by
    refine ((hr ⟨1 / 2, by norm_num⟩).comp hm).congr fun n => ?_
    have he : (⟨1 / 2 * (mesh n).val, mul_pos (by norm_num) (mesh n).property⟩ : Spacing) =
        mesh (n + 1) := by
      apply Subtype.ext
      change 1 / 2 * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹
      rw [one_div, pow_succ, mul_inv_rev]
    exact congrArg (fun a => b a / b (mesh n)) he
  have hb := log_slope_of_ratio hp hratio
  have hv := bounded_log_slope (v := fun n => (z (mesh n)).val * b (mesh n)) hL (hm.eventually hc)
  have hl := ((hb.sub hv).const_mul 2).const_add 3
  rw [sub_zero, mul_neg, ← sub_eq_add_neg] at hl
  refine hl.congr' ?_
  filter_upwards [hp, eventually_gt_atTop 0] with n hn hn'
  have hz : 0 < (z (mesh n)).val := (z (mesh n)).property
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  rw [Real.logb_mul hz.ne' hn.ne', ← sub_sub_cancel (3 * (n : ℝ)) (dyadicLog (boxSum ν) n),
    ← log_varianceUnit hν]
  unfold z
  field_simp
  ring

/-- The strict upper power for susceptibility gives the strict lower
endpoint for the dimension. The lower power at arbitrarily late radii
gives only a weak upper endpoint. -/
theorem exponent_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hlower : ∀ q : ℝ, q < 3 / 2 → ∃ᶠ n : ℕ in atTop, q * (n : ℝ) ≤ dyadicLog (boxSum ν) n)
    (hcomp : ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ a in (atBot : Filter Spacing),
      L ≤ (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val * b a ∧
      (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val * b a ≤ U)
    (hr : ∀ r : Spacing, Tendsto (fun a : Spacing =>
      b ⟨r.val * a.val, mul_pos r.property a.property⟩ / b a) atBot (𝓝 (r.val ^ Δ))) :
    1 / 2 < Δ ∧ Δ ≤ 3 / 4 := by
  have hs := dyadic_susceptibility_slope hν hcomp hr
  obtain ⟨ε, hε, C, hC, _, hX⟩ := StatisticalMechanics.PhaseDiagram.Decay.Planar.boundary_power hν
  have hu : 3 - 2 * Δ ≤ 2 - ε := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 C)).add_const (2 - ε)
    rw [zero_add] at h
    refine le_of_tendsto_of_tendsto hs h ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow := hX (2 ^ n) (by positivity)
    rw [← Threshold.boxSum_eq, Nat.cast_pow, Nat.cast_two] at hpow
    have hlog := Real.logb_le_logb_of_le one_lt_two (Threshold.boxSum_pos hν _) hpow
    rw [Real.logb_mul hC.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity), logb_two_pow] at hlog
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact hlog
  have hl : 3 / 2 ≤ 3 - 2 * Δ := by
    refine le_of_forall_lt_imp_le_of_dense fun q hq => ge_of_tendsto_of_frequently hs ?_
    exact ((hlower q hq).and_eventually (eventually_gt_atTop 0)).mono fun n hn =>
      (le_div_iff₀ (Nat.cast_pos.mpr hn.2)).mpr hn.1
  exact ⟨by linarith only [hu, hε], by linarith only [hl]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
