module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Volume
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating time slices of a radial function. A plane at
positive time t samples the radii above t with density 2πr. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event event_preserving)
open Planar.Recovery.Plane (future)

variable {t : ℝ}

theorem event_radius (t : ℝ) (p : Plane) :
    radius (event.symm (t,p)) = √(t^2+‖p‖^2) := by
  rw [radius,Fin.sum_univ_three,event_symm_zero,event_symm_one,event_symm_two,
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,add_assoc]

theorem plane (ht : 0 ≤ t) (g : ℝ → ℝ) :
    (∫ p : Plane, g (radius (event.symm (t,p)))) =
      2*π * ∫ r in Ioi t, r*g r := by
  let q := fun v : ℝ => √(t^2 + v^2)
  have hp (v : ℝ) (hv : 0 < v) : 0 < t^2 + v^2 := by positivity
  have hd (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt q (v / q v) (Ioi 0) v := by
    apply HasDerivAt.hasDerivWithinAt
    have h := (((hasDerivAt_id' v).pow 2).const_add (t^2)).sqrt (hp v hv).ne'
    refine h.congr_deriv ?_
    unfold q
    norm_num
    ring
  have hm : MonotoneOn q (Ioi 0) := by
    intro a ha b _ hab
    exact sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (le_of_lt ha) hab 2))
  have he : q '' Ioi 0 = Ioi t := by
    ext r
    constructor
    · rintro ⟨v,hv,rfl⟩
      apply lt_sqrt_of_sq_lt
      exact lt_add_of_pos_right _ (sq_pos_of_pos hv)
    intro hr
    have hh : 0 < r^2 - t^2 := sub_pos.mpr (pow_lt_pow_left₀ hr ht two_ne_zero)
    refine ⟨√(r^2-t^2),sqrt_pos.mpr hh,?_⟩
    unfold q
    rw [sq_sqrt hh.le,add_sub_cancel,sqrt_sq (ht.trans (le_of_lt hr))]
  simp_rw [event_radius]
  rw [plane_formula (fun v => g (q v)),← he,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm]
  refine congrArg (2*π * ·) (setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_))
  change v*g (q v) = (v / q v) * (q v*g (q v))
  rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr (hp v hv)).ne']

theorem slice (F : Point 2 → ℝ) (h : Integrable F) :
    (∫ x, F x) = ∫ t : ℝ, ∫ p : Plane, F (event.symm (t,p)) := by
  let g := fun y : ℝ × Plane => F (event.symm y)
  have hg : Integrable g := by
    rw [← event_preserving.integrable_comp_emb event.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    simpa only [g,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using h
  have h₁ : (∫ x, F x) = ∫ y, g y := by
    rw [← event_preserving.integral_comp event.toHomeomorph.toMeasurableEquiv.measurableEmbedding g]
    simp only [g,ContinuousLinearEquiv.symm_apply_apply]
  rw [h₁,Measure.volume_eq_prod,integral_prod _ hg]

theorem weighted {f g : ℝ → ℝ}
    (hf : Integrable (future.indicator fun x : Point 2 => f (x 0) * g (radius x))) :
    (∫ x, future.indicator (fun y : Point 2 => f (y 0) * g (radius y)) x) =
      2*π * ∫ t in Ioi (0:ℝ), f t * ∫ r in Ioi t, r*g r := by
  rw [slice _ hf,← integral_indicator measurableSet_Ioi,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · have h (p : Plane) : event.symm (t,p) ∈ future := by
      change 0 < event.symm (t,p) 0
      rwa [event_symm_zero]
    simp_rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),indicator_of_mem (h _),
      event_symm_zero,integral_const_mul,plane ht.le]
    ring
  have h (p : Plane) : event.symm (t,p) ∉ future := by
    change ¬ 0 < event.symm (t,p) 0
    rwa [event_symm_zero]
  simp_rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),indicator_of_notMem (h _),integral_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
