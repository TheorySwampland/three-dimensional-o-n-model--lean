module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Edge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strip taper has zero logarithmic price. On the diameter an
elementary primitive has removable endpoint limits, and the arc
integral is a sum of two integrable logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Filter MeasureTheory Set Real
open scoped Topology

def taperBase (u : ℝ) := baseWeight u * (log (1-u^2) / u^2)

def taperArc (r : ℝ) := log (2 * height r)

private def part (u : ℝ) := flat u * (-log (1-u^2))

private def action (u : ℝ) := part u + u / 2 - log (1+u)

private theorem log_bound {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ -log (1-u^2) ∧ -log (1-u^2) ≤ u^2 / (1-u^2) := by
  have hx : 0 < 1-u^2 := sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by decide))
  refine ⟨neg_nonneg.mpr (log_nonpos hx.le (sub_le_self _ (sq_nonneg _))), ?_⟩
  rw [← log_inv]
  exact (log_le_sub_one_of_pos (inv_pos.mpr hx)).trans_eq (by field_simp; ring)

private theorem part_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    part u ∈ Icc 0 (u * (1-u) / 4) := by
  rcases hu.1.eq_or_lt with he | h₁
  · simp [← he, part, flat]
  rcases hu.2.eq_or_lt with he | h₂
  · simp [he, part, flat]
  have hx := log_bound ⟨h₁, h₂⟩
  have hp := (flat_pos ⟨h₁, h₂⟩).le
  refine ⟨mul_nonneg hp hx.1, (mul_le_mul_of_nonneg_left hx.2 hp).trans ?_⟩
  have h₃ : 0 < 1-u^2 := sub_pos.mpr (pow_lt_one₀ h₁.le h₂ (by decide))
  have h₄ : 0 < 1-u := sub_pos.mpr h₂
  unfold flat
  field_simp
  nlinarith only [mul_pos h₁ h₄]

private theorem part_continuous : ContinuousOn part (Icc 0 1) := by
  intro u hu
  by_cases he : u = 0 ∨ u = 1
  · have hp : part u = 0 ∧ u * (1-u) / 4 = 0 := by
      rcases he with rfl | rfl <;> simp [part, flat]
    rw [ContinuousWithinAt, hp.1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (f := part) (h := fun t => t * (1-t) / 4) ?_
      (eventually_mem_nhdsWithin.mono fun _ h => (part_mem h).1)
      (eventually_mem_nhdsWithin.mono fun _ h => (part_mem h).2)
    have hv : ContinuousWithinAt (fun t : ℝ => t * (1-t) / 4) (Icc 0 1) u :=
      (show Continuous (fun t : ℝ => t * (1-t) / 4) by fun_prop).continuousWithinAt
    simpa only [hp.2] using hv.tendsto
  have h₁ := lt_of_le_of_ne hu.1 (Ne.symm (not_or.mp he).1)
  have h₂ := lt_of_le_of_ne hu.2 (not_or.mp he).2
  have h₃ : 0 < 1-u^2 := sub_pos.mpr (pow_lt_one₀ h₁.le h₂ (by decide))
  unfold part flat
  fun_prop (disch := positivity)

private theorem action_continuous : ContinuousOn action (Icc 0 1) := by
  refine (part_continuous.add (continuousOn_id.div_const 2)).sub
    ((continuousOn_const.add continuousOn_id).log ?_)
  exact fun u hu => (add_pos_of_pos_of_nonneg one_pos hu.1).ne'

private theorem action_deriv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt action (taperBase u) u := by
  have hx := hu.1
  have h₃ : 0 < 1-u^2 := sub_pos.mpr (pow_lt_one₀ hx.le hu.2 (by decide))
  have hd := hasDerivAt_id' u
  have hl := (((hd.pow 2).const_sub 1).log h₃.ne').neg
  convert! (((flat_deriv hx).mul hl).add (hd.div_const 2)).sub
    ((hd.const_add 1).log (by positivity)) using 1
  unfold taperBase flat baseWeight
  simp only [Pi.neg_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem taper_base_integrable : IntegrableOn taperBase (Ioo (-1) 1) := by
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (Ioo (-1 : ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hi.mono' (Measurable.aestronglyMeasurable (by unfold taperBase baseWeight; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume 0)]
    with x hx hn
  have hu : |x| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hn, abs_lt.mpr hx⟩
  obtain ⟨hl, hh⟩ := log_bound hu
  rw [sq_abs] at hl hh
  have hp : 0 < 1 - x^2 := by
    rw [← sq_abs x]
    exact sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by decide))
  have hs := sq_pos_of_ne_zero hn
  rw [taperBase, baseWeight, norm_mul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1 - x^2) / 4), norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_nonpos (neg_nonneg.mp hl)]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hs.le)
    (by positivity : 0 ≤ (1-x^2)/4)).trans
  field_simp
  norm_num

theorem taper_base_integral : (∫ u in Ioo (-1 : ℝ) 1, taperBase u) = 1 - 2 * log 2 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (taper_base_integrable.mono_set (Ioo_subset_Ioo_left (by norm_num)))
  have he (u : ℝ) : taperBase (-u) = taperBase u := by simp [taperBase, baseWeight]
  rw [diameter_sum taper_base_integrable, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [intervalIntegral.integral_add hi hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one action_continuous
      (fun _ hu => action_deriv hu) hi]
  norm_num [action, part, flat]
  ring

private theorem taper_arc_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    taperArc r = 2 * log 2 + (log r + log (1-r)) / 2 := by
  have hm := sub_pos.mpr hr.2
  have hu := hr.1
  rw [taperArc, height, log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity), log_mul hu.ne' hm.ne']
  ring

private theorem arc_aux : IntervalIntegrable (fun r => log (1-r)) volume 0 1 := by
  simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1

theorem taper_arc_integrable : IntegrableOn taperArc (Ioo 0 1) := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ?_
  have h : IntervalIntegrable (fun _ => 2 * log 2) volume 0 1 := intervalIntegrable_const
  refine (h.add ((intervalIntegral.intervalIntegrable_log'.add arc_aux).div_const 2)).congr_uIoo ?_
  rw [uIoo_of_le zero_le_one]
  exact fun _ hr => (taper_arc_eq hr).symm

theorem taper_arc_integral : (∫ r in Ioo (0 : ℝ) 1, taperArc r) = 2 * log 2 - 1 := by
  have he : EqOn taperArc (fun r => 2 * log 2 + (log r + log (1-r)) / 2) (Ioo 0 1) :=
    fun _ hr => taper_arc_eq hr
  have hl : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_add intervalIntegrable_const
      ((hl.add arc_aux).div_const 2), intervalIntegral.integral_const, intervalIntegral.integral_div,
    intervalIntegral.integral_add hl arc_aux, intervalIntegral.integral_comp_sub_left,
    sub_zero, sub_self, integral_log]
  simp [smul_eq_mul]
  ring

theorem taper_balanced :
    (∫ u in Ioo (-1 : ℝ) 1, taperBase u) + (∫ r in Ioo (0 : ℝ) 1, taperArc r) = 0 := by
  rw [taper_base_integral, taper_arc_integral]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
