module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Plane
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular average of the disappearing time strip gives the
singular radial weight 1/(2r). The quadratic error for the average
only uses a bound on the sampled first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)

variable {g : ℝ → ℝ} {C s t : ℝ}

def strip (s : ℝ) (g : ℝ → ℝ) :=
  ((fun x : Point 2 => x 0) ⁻¹' Ioc 0 s).indicator fun x => g (radius x)

theorem strip_integrable (s : ℝ) (hi : Integrable (fun x : Point 2 => g (radius x))) :
    Integrable (strip s g) := hi.indicator (measurableSet_Ioc.preimage (measurable_pi_apply 0))

theorem strip_formula (hi : Integrable (strip s g)) :
    (∫ x, strip s g x) = 2*π * ∫ t in Ioc (0:ℝ) s, ∫ r in Ioi t, r*g r := by
  rw [slice _ hi,← integral_indicator measurableSet_Ioc,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Ioc (0:ℝ) s
  · have h (p : Plane) : event.symm (t,p) ∈ (fun x : Point 2 => x 0) ⁻¹' Ioc 0 s := by
      rwa [mem_preimage,event_symm_zero]
    rw [indicator_of_mem ht]
    refine Eq.trans ?_ (plane ht.1.le g)
    exact integral_congr_ae (.of_forall fun p => indicator_of_mem (h p) _)
  rw [indicator_of_notMem ht,mul_zero]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  exact .of_forall fun p => indicator_of_notMem (show event.symm (t,p) ∉
    (fun x : Point 2 => x 0) ⁻¹' Ioc 0 s by rwa [mem_preimage,event_symm_zero]) _

theorem strip_singular (g : ℝ → ℝ) :
    (∫ x : Point 2, g (radius x)/(2*radius x)) = 2*π * ∫ r in Ioi (0:ℝ), r*g r := by
  rw [volume_formula (fun r => g r/(2*r))]
  have he : (∫ r in Ioi (0:ℝ), r^2 * (g r/(2*r))) = (∫ r in Ioi (0:ℝ), r*g r)/2 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hp : 0 < r := hr
    field_simp
  rw [he]
  ring

theorem tail_shift (hi : IntegrableOn (fun r => r*g r) (Ioi (0:ℝ)))
    (hb : ∀ r, |g r| ≤ C) (ht : 0 ≤ t) :
    |(∫ r in Ioi t, r*g r) - ∫ r in Ioi (0:ℝ), r*g r| ≤ t^2*C := by
  have hu : (∫ r in Ioi (0:ℝ), r*g r) =
      (∫ r in Ioc (0:ℝ) t, r*g r) + ∫ r in Ioi t, r*g r := by
    rw [← Ioc_union_Ioi_eq_Ioi ht]
    exact setIntegral_union (disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi ht))
  rw [hu,abs_sub_comm,add_sub_cancel_right,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := t*C) (by simp) (fun r hr => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos hr.1]
    exact mul_le_mul hr.2 (hb r) (abs_nonneg _) ht
  rw [Real.volume_real_Ioc_of_le ht,sub_zero]
  ring

theorem strip_error (hi : IntegrableOn (fun r => r*g r) (Ioi (0:ℝ)))
    (hh : Integrable (strip s g)) (hb : ∀ r, |g r| ≤ C) (hs : 0 < s) :
    |(∫ x, strip s g x) - s * (∫ x : Point 2, g (radius x)/(2*radius x))| ≤
      (2*π*C)*s^3 := by
  let H := fun t => ∫ r in Ioi t, r*g r
  have hC := (abs_nonneg _).trans (hb 0)
  have hH : IntegrableOn H (Ioc 0 s) :=
    (hi.continuousOn_Ici_primitive_Ioi.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have he : (∫ _ in Ioc (0:ℝ) s, H 0) = s*H 0 := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hs.le,sub_zero,smul_eq_mul]
  rw [strip_formula hh,strip_singular,mul_left_comm s (2*π),← mul_sub,
    abs_mul,abs_of_pos (mul_pos two_pos Real.pi_pos)]
  change 2*π * |(∫ t in Ioc (0:ℝ) s, H t) - s*H 0| ≤ _
  rw [← he,← integral_sub hH (integrableOn_const (by simp)),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const (C := s^2*C)
    (by simp) (fun t ht => ?_)) (mul_pos two_pos Real.pi_pos).le).trans_eq ?_
  · exact (tail_shift hi hb ht.1.le).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.1.le ht.2 2) hC)
  rw [Real.volume_real_Ioc_of_le hs.le,sub_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
end
