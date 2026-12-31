module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Plane
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exchange the integrals on the triangle 0 < t < r. The first
moment in t is half the square of the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)

variable {r : ℝ} {g : ℝ → ℝ}

theorem first_time (hr : 0 < r) : (∫ t in Ioo (0:ℝ) r, t) = r^2/2 := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hr.le,
    integral_id,zero_pow (by decide),sub_zero]

theorem row (hr : 0 < r) (b : ℝ) :
    (∫ t in Ioi (0:ℝ), if t < r then t*b else 0) = r^2*b/2 := by
  change (∫ t in Ioi (0:ℝ), (Iio r).indicator (fun t => t*b) t) = _
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,integral_mul_const,first_time hr]
  ring

theorem triangle (hg : Measurable g) (hi : IntegrableOn (fun r => r^2*g r) (Ioi (0:ℝ))) :
    (∫ t in Ioi (0:ℝ), t * ∫ r in Ioi t, g r) = (∫ r in Ioi (0:ℝ), r^2*g r)/2 := by
  let K := fun t r => if t < r then t * g r else 0
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hm : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_fst.mul (hg.comp measurable_snd)) measurable_const
  have hk : Integrable (Function.uncurry K) (ν.prod ν) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine .of_forall fun r => ?_
      change Integrable ((Iio r).indicator (fun t : ℝ => t*g r)) ν
      unfold ν
      rw [integrable_indicator_iff measurableSet_Iio,IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
      exact (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine ((show Integrable (fun r => r^2*g r) ν from hi).norm.div_const 2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hh : 0 < r := hr
    change ‖r^2*g r‖/2 = ∫ t in Ioi (0:ℝ), ‖K t r‖
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg r),← row hh]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    dsimp only [K]
    split
    · rw [norm_mul,Real.norm_of_nonneg (le_of_lt ht)]
    rw [norm_zero]
  have he : (∫ t in Ioi (0:ℝ), t * ∫ r in Ioi t, g r) = ∫ t, ∫ r, K t r ∂ν ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change t * (∫ r in Ioi t, g r) =
      ∫ r in Ioi (0:ℝ), (Ioi t).indicator (fun r => t*g r) r
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right
      (Ioi_subset_Ioi (le_of_lt ht)),integral_const_mul]
  rw [he,integral_integral_swap hk,← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => row hr (g r)

theorem average (hg : Measurable g) (hi : Integrable (fun x : Point 2 => g (radius x)))
    (hh : Integrable (future.indicator fun x : Point 2 => x 0 * (g (radius x)/radius x))) :
    (∫ x, future.indicator (fun y : Point 2 => y 0 * (g (radius y)/radius y)) x) =
      (∫ x : Point 2, g (radius x))/4 := by
  have ht := (volume_integrable g).mp hi
  have he (t : ℝ) (ht : 0 < t) :
      (∫ r in Ioi t, r*(g r/r)) = ∫ r in Ioi t, g r := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (ht.trans hr).ne']
  rw [weighted (f := fun x => x) (g := fun r => g r/r) hh,volume_formula g]
  have h : (∫ t in Ioi (0:ℝ), t * ∫ r in Ioi t, r*(g r/r)) =
      ∫ t in Ioi (0:ℝ), t * ∫ r in Ioi t, g r :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => congrArg (t * ·) (he t ht))
  rw [h,triangle hg ht]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
