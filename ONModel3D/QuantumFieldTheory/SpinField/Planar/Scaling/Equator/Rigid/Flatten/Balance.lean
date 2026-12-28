module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Edge
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center the flattened coordinates at the angle. The two tails of
the lower edge pair by reflection around -1/2. Their sum has a fixed
sign, and a continuous primitive gives its integral at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Filter Set MeasureTheory Real
open scoped Topology

def vertex (c y : ℝ) := shift c (c + y)

def reflected (c y : ℝ) := vertex c y + vertex c (-1 - y)

def binary (c : ℝ) := c * log c + (1 - c) * log (1 - c)

private def primitive (c y : ℝ) :=
  2 * ((y + 1) * log (y + 1) + y * log y -
    (y + c) * log (y + c) - (y + (1 - c)) * log (y + (1 - c)))

variable {c y : ℝ}

theorem vertex_split (c y : ℝ) :
    vertex c y = log (y + 1) + log y - 2 * log (y + c) := by
  rw [vertex, shift, step, step, show c + y + (1 - c) = y + 1 by ring,
    show c + y + -c = y by ring, add_comm c y]
  ring

theorem reflected_split (c y : ℝ) :
    reflected c y = 2 * (log (y + 1) + log y - log (y + c) - log (y + (1 - c))) := by
  rw [reflected, vertex_split, vertex_split, show -1 - y + 1 = -y by ring,
    show -1 - y + c = -(y + (1 - c)) by ring, show -1 - y = -(y + 1) by ring,
    log_neg_eq_log, log_neg_eq_log, log_neg_eq_log]
  ring

theorem reflected_nonpos (hc : c ∈ Icc (0 : ℝ) 1) (hy : 0 < y) : reflected c y ≤ 0 := by
  have h₁ := hc.1
  have h₂ := sub_nonneg.mpr hc.2
  have he : (y + 1) * y ≤ (y + c) * (y + (1 - c)) := by
    nlinarith only [mul_nonneg h₁ h₂]
  have hh := Real.log_le_log (by positivity) he
  rw [log_mul (by positivity) hy.ne', log_mul (by positivity) (by positivity)] at hh
  rw [reflected_split]
  linarith only [hh]

private theorem residual_limit (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun y => (y+a) * (log (y+a) - log y)) atTop (𝓝 a) := by
  have hm : Tendsto (fun y : ℝ => a + a^2/y) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_id.const_div_atTop (a ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hh := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hy (add_pos_of_pos_of_nonneg hy ha)))
      (add_nonneg hy.le ha)
    rw [log_div hy.ne' (by positivity), mul_sub, mul_sub,
      mul_div_cancel₀ y (show y + a ≠ 0 by positivity), mul_one] at hh
    linarith only [hh]
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [← log_div (by positivity) hy.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity))
    (add_nonneg hy.le ha)).trans_eq
  field_simp
  ring

private theorem primitive_limit (hc : c ∈ Icc (0 : ℝ) 1) :
    Tendsto (primitive c) atTop (𝓝 0) := by
  have h := (((residual_limit 1 zero_le_one).sub (residual_limit c hc.1)).sub
    (residual_limit (1-c) (sub_nonneg.mpr hc.2))).const_mul 2
  rw [sub_self, mul_zero] at h
  refine h.congr fun y => ?_
  unfold primitive
  ring

private theorem primitive_continuous (c : ℝ) : Continuous (primitive c) := by
  unfold primitive
  fun_prop

private theorem primitive_deriv (hc : c ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    HasDerivAt (primitive c) (reflected c y) y := by
  have h (a : ℝ) (ha : 0 ≤ a) :
      HasDerivAt (fun x => (x + a) * log (x + a)) (log (y+a) + 1) y := by
    simpa only [Function.comp_def, mul_one] using!
      (hasDerivAt_mul_log (add_pos_of_pos_of_nonneg hy ha).ne').comp y
        ((hasDerivAt_id' y).add_const a)
  convert! ((((h 1 zero_le_one).add (hasDerivAt_mul_log hy.ne')).sub (h c hc.1)).sub
    (h _ (sub_nonneg.mpr hc.2))).const_mul 2 using 1
  rw [reflected_split]
  ring

theorem reflected_integrable (hc : c ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (reflected c) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonpos (primitive_continuous c).continuousWithinAt
    (fun _ hy => primitive_deriv hc hy) (fun _ hy => reflected_nonpos hc hy) (primitive_limit hc)

theorem reflected_integral (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ y in Ioi (0 : ℝ), reflected c y) = 2 * binary c := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (primitive_continuous c).continuousWithinAt
    (fun _ hy => primitive_deriv hc hy) (reflected_integrable hc) (primitive_limit hc)]
  simp only [primitive, binary, zero_add, log_one, log_zero]
  ring

private theorem log_reflect (a : ℝ) :
    IntervalIntegrable (fun r => log (a - r)) volume 0 1 := by
  simpa only [sub_sub_cancel, sub_self] using
    (intervalIntegral.intervalIntegrable_log' (a := a) (b := a - 1)).comp_sub_left a

private theorem top_integrability (c : ℝ) :
    IntervalIntegrable (top c) volume 0 1 := by
  have hu : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  exact (((log_reflect 1).add hu).sub ((log_reflect c).const_mul 2)).congr
    (fun r _ => (top_split c r).symm)

theorem top_integrable (c : ℝ) : IntegrableOn (top c) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (top_integrability c)

theorem top_integral (c : ℝ) :
    (∫ r in Ioo (0 : ℝ) 1, top c r) = -(2 * binary c) := by
  have hu : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [top_split]
  rw [intervalIntegral.integral_sub ((log_reflect 1).add hu) ((log_reflect c).const_mul 2),
    intervalIntegral.integral_add (log_reflect 1) hu, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    sub_zero, sub_self, sub_zero, integral_log, integral_log,
    show log (c - 1) = log (1 - c) by rw [← log_neg_eq_log, neg_sub]]
  simp only [binary, log_one, log_zero]
  ring

theorem balance (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ y in Ioi (0 : ℝ), reflected c y) + (∫ r in Ioo (0 : ℝ) 1, top c r) = 0 := by
  rw [reflected_integral hc, top_integral, add_neg_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
