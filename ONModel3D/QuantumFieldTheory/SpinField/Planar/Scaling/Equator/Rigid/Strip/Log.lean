module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The logarithmic increment has finite square integral on the whole
line. The two singularities are local and the tails are reflections of
one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set

def step (a x : ℝ) := Real.log (x + a) - Real.log x

private theorem rpow_local {α : ℝ} (ha : -1 < α) :
    LocallyIntegrable (fun x : ℝ => |x| ^ α) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := -α) (by simp) (by simp; linarith)
    (Eventually.of_forall fun x => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, neg_neg, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

private theorem log_sq_bound {x : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ Real.log x) :
    Real.log x ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
  have h := pow_le_pow_left₀ hl (Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 4)) 2
  rw [div_pow, ← Real.rpow_mul_natCast hx] at h
  exact h.trans_eq (by norm_num; ring)

/-- Square integrability near every real singularity of a translated log. -/
theorem log_sq_local : LocallyIntegrable (fun x : ℝ => Real.log x ^ 2) volume := by
  have h₁ := rpow_local (by norm_num : (-1 : ℝ) < 1 / 2)
  have h₂ := rpow_local (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hh : LocallyIntegrable (fun x : ℝ =>
      16 * (|x| ^ (1 / 2 : ℝ) + |x| ^ (-(1 / 2) : ℝ))) volume := by
    rw [locallyIntegrable_iff]
    exact fun _ hk => ((h₁.add h₂).integrableOn_isCompact hk).const_mul 16
  refine hh.mono (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_add, ← Real.log_abs x]
  rcases le_total 0 (Real.log |x|) with hl | hl
  · exact le_add_of_le_of_nonneg (log_sq_bound (abs_nonneg _) hl) (by positivity)
  have hp := log_sq_bound (inv_nonneg.mpr (abs_nonneg x))
    (by rw [Real.log_inv]; exact neg_nonneg.mpr hl)
  rw [Real.log_inv, neg_sq, ← Real.rpow_neg_eq_inv_rpow] at hp
  exact le_add_of_nonneg_of_le (by positivity) hp

private theorem sq_difference {f g : ℝ → ℝ} {A : Set ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2) A) (hg : IntegrableOn (fun x => g x ^ 2) A)
    (mf : Measurable f) (mg : Measurable g) :
    IntegrableOn (fun x => (f x - g x) ^ 2) A := by
  refine ((hf.add hg).const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f x - g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2)
  nlinarith only [sq_nonneg (f x + g x)]

theorem step_local (a : ℝ) : LocallyIntegrable (fun x => step a x ^ 2) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have ha : IsCompact ((fun x : ℝ => x + a) '' K) := hK.image (by fun_prop)
  have ht := (integrable_indicator_iff ha.measurableSet).mpr (log_sq_local.integrableOn_isCompact ha)
  have hi := (measurePreserving_add_right volume a).integrable_comp_of_integrable ht
  have hf : IntegrableOn (fun x => Real.log (x + a) ^ 2) K := by
    refine hi.integrableOn.congr_fun ?_ hK.measurableSet
    intro x hx
    exact indicator_of_mem (mem_image_of_mem (fun t : ℝ => t + a) hx) _
  exact sq_difference hf (log_sq_local.integrableOn_isCompact hK) (by fun_prop) (by fun_prop)

private theorem step_right : IntegrableOn (fun x => step 1 x ^ 2) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).mono'
    (Measurable.aestronglyMeasurable (by unfold step; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  have hn : 0 ≤ step 1 x := sub_nonneg.mpr (Real.log_le_log hx' (by linarith))
  have hb : step 1 x ≤ x⁻¹ := by
    rw [step, ← Real.log_div (by positivity) hx'.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
    rw [add_div, div_self hx'.ne', one_div]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg_eq_inv_rpow,
    Real.rpow_two]
  exact pow_le_pow_left₀ hn hb 2

private theorem step_left : IntegrableOn (fun x => step 1 x ^ 2) (Iio (-2)) := by
  have hr := (integrable_indicator_iff measurableSet_Ioi).mpr step_right
  have hl := (volume.measurePreserving_sub_left (-1 : ℝ)).integrable_comp_of_integrable hr
  refine hl.integrableOn.congr_fun ?_ measurableSet_Iio
  intro x hx
  have hu : -1 - x ∈ Ioi (1 : ℝ) := by
    rw [mem_Iio] at hx
    rw [mem_Ioi]
    linarith
  rw [Function.comp_apply, indicator_of_mem hu]
  have he : step 1 (-1 - x) = -step 1 x := by
    rw [step, step, show -1 - x + 1 = -x by ring, show -1 - x = -(x+1) by ring,
      Real.log_neg_eq_log, Real.log_neg_eq_log, neg_sub]
  rw [he, neg_sq]

theorem step_one : Integrable (fun x => step 1 x ^ 2) := by
  have h := step_left.union (((step_local 1).integrableOn_isCompact
    (isCompact_Icc (a := (-2 : ℝ)) (b := 1))).union step_right)
  rw [← integrableOn_univ]
  apply h.mono_set
  intro x _
  simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
