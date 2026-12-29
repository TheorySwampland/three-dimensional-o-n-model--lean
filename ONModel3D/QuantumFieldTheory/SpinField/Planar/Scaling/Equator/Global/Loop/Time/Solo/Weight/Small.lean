module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retained mass and the cost near the aperture -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Weight

open MeasureTheory Real Set Filter
open Potential.Power (law probability support)
open UniqueCFT.Selection.FiniteArm

variable {p ε θ u : ℝ}

private theorem truncated {a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∫ z, if z ≤ a then (1:ℝ) else 0 ∂law p) = a^p := by
  rw [Potential.Power.integral hp, slopeMoment, ← integral_power_density hp ha]
  have hi : Ioc (0:ℝ) 1 ∩ Iic a = Ioc 0 a := by ext z; simp only [mem_inter_iff,mem_Ioc,mem_Iic]; grind
  rw [← hi,← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  by_cases hz : z ≤ a <;> simp [Set.indicator, hz]

theorem retain_le (hp : 0 < p) (he : 0 < ε) (ht : 0 < θ) :
    q p ε θ ≤ ∫ z, retain (ε*z) θ ∂law p := by
  let := probability hp
  let a := min (θ/ε) 1
  have ha : 0 < a := lt_min (div_pos ht he) one_pos
  have hu : a ≤ 1 := min_le_right ..
  have heq : q p ε θ = a^p := by
    rcases le_total (θ/ε) 1 with h|h
    · rw [q, min_eq_left (rpow_le_one (by positivity) h hp.le)]
      simp [a,h]
    rw [q,min_eq_right (one_le_rpow h hp.le),show a = 1 from min_eq_right h,one_rpow]
  have hm : Measurable (fun z => retain (ε*z) θ) :=
    Measurable.ite (measurableSet_lt ((measurable_const.mul measurable_id).div_const _)
      measurable_const) measurable_const measurable_const
  have hmi : Integrable (fun z => retain (ε*z) θ) (law p) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    unfold retain
    split <;> simp
  have hni : Integrable (fun z => if z ≤ a then (1:ℝ) else 0) (law p) :=
    (integrable_const _).indicator measurableSet_Iic
  rw [heq,← truncated hp ha.le hu]
  refine integral_mono_ae hni hmi (.of_forall fun z => ?_)
  simp only [retain]
  split
  · rename_i h
    have hz := (le_div_iff₀ he).mp (h.trans (min_le_left _ _))
    rw [ite_eq_left (by linarith only [ht,hz])]
  split <;> norm_num

private theorem near_point (hp : 0 < p) (hp' : p ≤ 1/12) (he : 0 < ε) (ht : 0 < θ)
    {β : ℝ} (hu : β ≤ ε) : near β θ ≤ ε^(1/12:ℝ)*cap p ε θ := by
  have hcap : 0 ≤ cap p ε θ := by unfold cap q; positivity
  unfold near
  split
  · rename_i h
    have hθ : θ ≤ ε := by linarith
    have hq : (θ/ε)^p ≤ 1 := rpow_le_one (by positivity) ((div_le_one he).mpr hθ) hp.le
    rw [cap,q,min_eq_left hq,min_eq_left (hq.trans ((one_le_div ht).mpr hθ))]
    conv_lhs => rw [← mul_div_cancel₀ θ he.ne',mul_rpow he.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge (div_pos ht he) ((div_le_one he).mpr hθ) hp')
      (by positivity)
  positivity

private theorem average_near (hp : 0 < p) (hp' : p ≤ 1/12) (he : 0 < ε) (ht : 0 < θ)
    (hu : u ≤ ε) (hu' : 0 < u) :
    (∫ z, near (u*z) θ ∂law p) ≤ ε^(1/12:ℝ)*cap p ε θ := by
  let := probability hp
  by_cases hi : Integrable (fun z => near (u*z) θ) (law p)
  · have h := integral_mono_ae hi (integrable_const (ε^(1/12:ℝ)*cap p ε θ)) (by
      filter_upwards [support p] with z hz
      exact near_point hp hp' he ht ((mul_le_of_le_one_right hu'.le hz.2).trans hu))
    simpa using h
  rw [integral_undef hi]
  unfold cap q
  positivity

theorem near_le (hp : 0 < p) (hp' : p ≤ 1/12) (he : 0 < ε) (ht : 0 < θ) :
    (∫ z, near (ε*z) θ ∂law p) ≤ ε^(1/12:ℝ)*cap p ε θ :=
  average_near hp hp' he ht le_rfl he

theorem half_near_le (hp : 0 < p) (hp' : p ≤ 1/12) (he : 0 < ε) (ht : 0 < θ) :
    (∫ z, near (ε*z/2) θ ∂law p) ≤ ε^(1/12:ℝ)*cap p ε θ := by
  simp_rw [mul_div_right_comm ε _ (2:ℝ)]
  exact average_near hp hp' he ht (half_le_self he.le) (half_pos he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Weight
end
