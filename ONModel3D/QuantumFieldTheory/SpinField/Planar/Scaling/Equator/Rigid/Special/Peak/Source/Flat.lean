module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Scale
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The flat positive source has a finite compensated coefficient.
Its fourth moment is finite even at the vacuum singularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

structure Flat (g : Point 2 → ℝ) (U C c η : ℝ) : Prop where
  measurable : Measurable g
  collision : ∀ x ≠ 0, radius x ≤ 1 → |g x - vacuum U x| ≤ C * radius x ^ (η - 5)
  decay : ∀ x ≠ 0, radius x ^ 6 * |g x| ≤ C * exp (-c * radius x)

variable {g : Point 2 → ℝ} {U C c η d : ℝ}

namespace Flat

theorem bound (h : Flat g U C c η) (hC : 0 ≤ C) (hc : 0 < c)
    {x : Point 2} (hx : x ≠ 0) :
    |vacuum U x - g x| ≤ (C + U ^ 2) * contactWeight η (radius x) := by
  have hr := Stress.Geometry.radius_pos hx
  rw [abs_sub_comm, contactWeight]
  split
  next hl =>
    exact (h.collision x hx hl).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
        (rpow_pos_of_pos hr _).le)
  next =>
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hr.le)
    have hh := (h.decay x hx).trans (mul_le_of_le_one_right hC he)
    have hp := (le_div_iff₀' (pow_pos hr 6)).mpr hh
    rw [← div_eq_mul_inv, add_div]
    refine (abs_sub _ _).trans (add_le_add hp ?_)
    rw [vacuum, abs_of_nonneg (by positivity)]

theorem integrable (h : Flat g U C c η) (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η) :
    Integrable (flatPair U g) := by
  have hm := quadratic_measurable.mul ((vacuum_measurable U).sub h.measurable)
  refine ((integrable_majorant hη).const_mul (C + U ^ 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx
  rw [flatPair, Real.norm_eq_abs, abs_mul, abs_of_nonneg (quadratic_nonneg x)]
  exact (mul_le_mul_of_nonneg_left (h.bound hC hc hx) (quadratic_nonneg x)).trans_eq
    (mul_left_comm _ _ _)

theorem fourth (h : Flat g U C c η) (hc : 0 < c) :
    Integrable (fun x => quadratic x ^ 2 * |g x|) := by
  have hi : Integrable (fun x : Point 2 => exp (-c * radius x) / radius x ^ 2) := by
    apply integrable_radius (f := fun r => exp (-c * r) / r ^ 2)
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    field_simp
  refine (hi.const_mul (C / 16)).mono'
    ((quadratic_measurable.pow_const 2).mul (continuous_abs.measurable.comp h.measurable)).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx
  have hr := Stress.Geometry.radius_pos hx
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ quadratic x ^ 2 * |g x|), quadratic]
  have hh := div_le_div_of_nonneg_right (h.decay x hx) (by positivity : 0 ≤ 16 * radius x ^ 2)
  convert hh using 1 <;> field_simp
  ring

end Flat

theorem strong_source_limit {K : ℝ → Point 2 → ℝ} {e : ℝ → ℝ}
    (hd : 0 < d) (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η)
    (hg : Flat g U C c η) (hm : ∀ᶠ T in atTop, Measurable (K T))
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ T in atTop, ∀ x ≠ 0,
      T ^ (1 / d) * |localKernel (T ^ (1 / d)) (K T) x - g x| ≤
        e T * contactWeight η (radius x)) :
    Tendsto (fun T : ℝ => sourceIntegral U K T - (∫ x, flatPair U g x) * T ^ (1 / d))
      atTop (𝓝 0) := by
  have hl := tendsto_rpow_atTop (one_div_pos.mpr hd)
  have hu := (tendsto_const_nhds (x := ∫ x, quadratic x ^ 2 * |g x|)).div_atTop hl
  have ht := hu.add (he.mul_const (∫ x, majorant η x))
  rw [zero_mul, add_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hl.eventually_gt_atTop 0, hm, hb] with T hL hK h
  rw [Function.comp_apply, sourceIntegral_scale U T K hL, mul_comm _ (T ^ (1 / d))]
  have hmF : Measurable (localKernel (T ^ (1 / d)) (K T)) := by
    unfold localKernel
    fun_prop
  exact plane_difference U hL hmF (hg.integrable hC hc hη) (hg.fourth hc) hη h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
