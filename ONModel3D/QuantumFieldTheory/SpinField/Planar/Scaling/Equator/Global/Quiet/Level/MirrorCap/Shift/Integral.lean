module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Slice
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! First normal moment of the stereographic weight on the half
space. Integrate the time coordinate first and use a planar radial
integral for the remaining two coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Critical.Rotation (Plane)
open Rigid.Special.Axis.Reading (event event_preserving)

private theorem rational {A : ℝ} (ha : 0 < A) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t / (A + t^2/4)^(n+2)) = (2 / (n+1 : ℝ)) / A^(n+1) := by
  let g (t : ℝ) := -(2 / (n+1 : ℝ)) / (A + t^2/4)^(n+1)
  have hd (t : ℝ) : HasDerivAt g (t / (A + t^2/4)^(n+2)) t := by
    have h : HasDerivAt (fun u => A + u^2/4) (t/2) t := by
      refine ((((hasDerivAt_id' t).pow 2).div_const 4).const_add A).congr_deriv ?_
      norm_num
      ring
    have he := (hasDerivAt_const t (-(2/(n+1:ℝ)))).div (h.fun_pow (n+1)) (by positivity)
    refine he.congr_deriv ?_
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,zero_mul,zero_sub,neg_mul,neg_neg]
    rw [pow_succ _ (n+1),pow_succ _ n]
    field_simp
  have ht : Tendsto (fun t : ℝ => A + t^2/4) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left ha.le)
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num))
  have hg : Tendsto g atTop (𝓝 0) :=
    ((tendsto_pow_atTop (Nat.succ_ne_zero n)).comp ht).const_div_atTop _
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun t _ => hd t) (fun t ht => by have : 0 < t := ht; positivity) hg
  simpa [g,neg_div] using h

theorem moment_integrable :
    Integrable (future.indicator (fun x : Point 2 => x 0 * Sphere.weight 4 x)) := by
  have hi : Integrable (fun x : Point 2 => x 0 * Sphere.weight 4 x) := by
    refine (weight_integrable (show (3:ℝ)/2 < 3 by norm_num)).mono'
      ((continuous_apply 0).mul (smooth_weight 4).continuous).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos _ _)]
    refine (mul_le_mul_of_nonneg_right (bound_time x) (weight_pos _ _).le).trans_eq ?_
    rw [Sphere.weight,Sphere.weight,mul_comm,← Real.rpow_add_one (by positivity)]
    norm_num
  exact hi.indicator ((isOpen_lt continuous_const (continuous_apply 0)).measurableSet)

private theorem moment_time (p : Plane) :
    (∫ t : ℝ, future.indicator (fun x : Point 2 => x 0 * Sphere.weight 4 x)
      (event.symm (t,p))) = (2/3:ℝ)/(1+‖p‖^2/4)^3 := by
  let A := 1+‖p‖^2/4
  have ha : 0 < A := by unfold A; positivity
  have he (t : ℝ) : 1 + radius (event.symm (t,p))^2/4 = A + t^2/4 := by
    rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three,
      event_symm_zero,event_symm_one,event_symm_two]
    unfold A
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    ring
  have hh := rational ha 2
  norm_num at hh
  refine Eq.trans ?_ hh
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have ht : event.symm (t,p) ∈ future ↔ t ∈ Ioi (0:ℝ) := by
    change 0 < event.symm (t,p) 0 ↔ 0 < t
    rw [event_symm_zero]
  simp only [indicator,ht,event_symm_zero,Sphere.weight,he]
  split
  · rw [Real.rpow_neg (by positivity),show (A+t^2/4)^(4:ℝ) = (A+t^2/4)^4 from Real.rpow_natCast _ 4,
      div_eq_mul_inv t]
  · rfl

theorem moment :
    (∫ x, future.indicator (fun y : Point 2 => y 0 * Sphere.weight 4 y) x) = 4*π/3 := by
  let F := future.indicator (fun x : Point 2 => x 0 * Sphere.weight 4 x)
  let g := fun y : ℝ × Plane => F (event.symm y)
  have hg : Integrable g := by
    rw [← event_preserving.integrable_comp_emb event.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    simpa only [g,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using moment_integrable
  have h₁ : (∫ x, F x) = ∫ y, g y := by
    rw [← event_preserving.integral_comp event.toHomeomorph.toMeasurableEquiv.measurableEmbedding g]
    simp only [g,ContinuousLinearEquiv.symm_apply_apply]
  let f (r : ℝ) := (2/3:ℝ) / (1 + r^2/4)^3
  have h₂ : (∫ y, g y) = ∫ p : Plane, f ‖p‖ := by
    rw [Measure.volume_eq_prod,integral_prod_symm _ hg]
    exact integral_congr_ae (.of_forall moment_time)
  have hvol : (volume : Measure Plane).real (Metric.ball 0 1) = π := by
    rw [Measure.real_def,EuclideanSpace.volume_ball_fin_two]
    norm_num [ENNReal.toReal_ofReal Real.pi_pos.le]
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have h₃ : (∫ p : Plane, f ‖p‖) = (2:ℕ) • π • ∫ r in Ioi (0:ℝ), r • f r := by
    simpa only [hdim,hvol,Nat.reduceSub,pow_one] using integral_fun_norm_addHaar (volume : Measure Plane) f
  have hr := rational (A := 1) one_pos 1
  norm_num at hr
  have he (r : ℝ) : r • f r = (2/3:ℝ) * (r/(1+r^2/4)^3) := by
    rw [smul_eq_mul]
    unfold f
    ring
  refine (h₁.trans (h₂.trans h₃)).trans ?_
  simp_rw [he,integral_const_mul,hr,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
