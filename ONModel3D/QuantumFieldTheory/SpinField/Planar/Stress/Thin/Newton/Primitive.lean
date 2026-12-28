module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Plane
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integrating the difference of two slices

On a transverse disk the radial change of variable produces a lower
interval and an upper interval. The latter shrinks at infinity, where
the weighted kernel stays bounded.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

open Set

variable {P : FieldLaw 1} {C : ℝ → ℝ} {B t d : ℝ}

theorem gap_sq (t r : ℝ) : gap t r ^ 2 = t ^ 2 + r ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem le_gap (t r : ℝ) : r ≤ gap t r := by
  have h := gap_sq t r
  have hp : 0 ≤ gap t r := Real.sqrt_nonneg _
  nlinarith [sq_nonneg t]

theorem gap_derivative (ht : 0 < t) (r : ℝ) :
    HasDerivAt (gap t) (r / gap t r) r := by
  have h := ((hasDerivAt_pow 2 r).const_add (t^2)).sqrt (by positivity)
  convert h using 1
  · rfl
  norm_num [gap]
  ring

def weighted (C : ℝ → ℝ) (x : ℝ) := x * C x

theorem weighted_continuous (h : Covariance.Radial P C B) :
    ContinuousOn (weighted C) (Ioi 0) := continuousOn_id.mul h.continuous

theorem weighted_bound (h : Covariance.Radial P C B) (ht : 0 < t) :
    0 ≤ weighted C t ∧ weighted C t ≤ B :=
  ⟨mul_nonneg ht.le (h.bound _ ht).1, (le_div_iff₀' ht).mp (h.bound t ht).2⟩

theorem weighted_interval (h : Covariance.Radial P C B) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (weighted C) volume x y :=
  ((weighted_continuous h).mono (by simp [uIcc, Icc_subset_Ioi_iff, hx, hy])).intervalIntegrable

theorem radial_change (h : Covariance.Radial P C B) (ht : 0 < t) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, r * C (gap t r)) =
      ∫ x in t..gap t R, weighted C x := by
  have hd : Continuous (fun r => r / gap t r) :=
    continuous_id.div (continuous_gap t) fun r => (gap_pos ht r).ne'
  have hs : ContinuousOn (weighted C) (gap t '' uIcc 0 R) :=
    (weighted_continuous h).mono (by rintro _ ⟨r, _, rfl⟩; exact gap_pos ht r)
  have he := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := R)
    (fun r _ => gap_derivative ht r) hd.continuousOn hs
  rw [gap_zero ht.le] at he
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Function.comp_apply, weighted]
  have hp := gap_pos ht r
  field_simp

theorem integral_diff_disk (h : Covariance.Radial P C B) (ht : 0 < t) (hd : 0 ≤ d) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, r * diff C t d r) =
      (∫ x in t..t+d, weighted C x) - ∫ x in gap t R..gap (t+d) R, weighted C x := by
  have ht' := add_pos_of_pos_of_nonneg ht hd
  have hi (s : ℝ) (hs : 0 < s) :
      IntervalIntegrable (fun r => r * C (gap s r)) volume 0 R :=
    (continuous_id.mul
      (h.continuous.comp_continuous (continuous_gap s) (fun x => gap_pos hs x))).intervalIntegrable _ _
  simp only [diff, mul_sub]
  rw [intervalIntegral.integral_sub (hi _ ht) (hi _ ht'), radial_change h ht, radial_change h ht']
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (weighted_interval h ht ht')
    (weighted_interval h ht' (gap_pos ht' R))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (weighted_interval h ht (gap_pos ht R))
    (weighted_interval h (gap_pos ht R) (gap_pos ht' R))
  linarith only [h₁, h₂]

theorem gap_sub_tendsto (ht : 0 < t) (hd : 0 ≤ d) :
    Tendsto (fun R => gap (t+d) R - gap t R) atTop (𝓝 0) := by
  have hg : Tendsto (fun R => gap (t+d) R + gap t R) atTop atTop :=
    tendsto_atTop_mono (fun R => (le_gap (t+d) R).trans
      (le_add_of_nonneg_right (gap_pos ht R).le)) tendsto_id
  refine (tendsto_const_nhds (x := (t+d)^2 - t^2)).div_atTop hg |>.congr fun R => ?_
  apply (div_eq_iff (add_pos (gap_pos (add_pos_of_pos_of_nonneg ht hd) R) (gap_pos ht R)).ne').mpr
  rw [mul_comm, ← sq_sub_sq, gap_sq, gap_sq]
  ring

theorem integral_diff_tendsto (h : Covariance.Radial P C B) (ht : 0 < t) (hd : 0 ≤ d) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..R, r * diff C t d r) atTop
      (𝓝 (∫ x in t..t+d, weighted C x)) := by
  have hd' := gap_pos (add_pos_of_pos_of_nonneg ht hd)
  have h₀ : Tendsto (fun R => ∫ x in gap t R..gap (t+d) R, weighted C x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_)
      (by simpa using (gap_sub_tendsto ht hd).abs.const_mul B)
    intro x hx
    have hp : 0 < x := (lt_min (gap_pos ht R) (hd' R)).trans hx.1
    rw [Real.norm_of_nonneg (weighted_bound h hp).1]
    exact (weighted_bound h hp).2
  simp only [integral_diff_disk h ht hd]
  simpa using h₀.const_sub (∫ x in t..t+d, weighted C x)

theorem diff_integral (h : Covariance.Radial P C B) (ha : Covariance.Axis C)
    (ht : 0 < t) (hd : 0 ≤ d) :
    IntegrableOn (fun r => r * diff C t d r) (Ioi (0 : ℝ)) ∧
      (∫ r in Ioi (0 : ℝ), r * diff C t d r) = ∫ x in t..t+d, weighted C x := by
  have he := integral_diff_tendsto h ht hd
  have hi : IntegrableOn (fun r => r * diff C t d r) (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ 0
      (fun R => (continuous_id.mul (continuous_diff h ht hd)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) tendsto_id (he.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hR] at hr
    exact (Real.norm_of_nonneg (mul_nonneg hr.1 (diff_nonneg h ha ht hd r))).symm
  exact ⟨hi, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id) he⟩

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
