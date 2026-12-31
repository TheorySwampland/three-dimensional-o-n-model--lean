module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Shear
import Mathlib.Tactic.Linarith

/-! A small displacement of both insertions moves the polynomial
velocity. The displaced cutoff can then be returned to its original
position within the annulus of conservation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor)
open Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)
open Source.Flux.Pole (region)
open Radial.Cylinder (Flat integrable_density charge_sub)
open Radial.Forecast.Experiment (enlarge_bound)
open scoped Topology ContDiff

variable {T U S : Point 2 → Tensor} {V : Point 2 → Point 2} {D h : ℝ} {a : Point 2}

def band (D : ℝ) := Source.Flux.Pole.region (3*D/4) (2*D)

def Balanced (T : Point 2 → Tensor) (D : ℝ) : Prop :=
  ∀ V : Point 2 → Point 2, ContDiff ℝ ∞ V → Killing V → Flat T V (band D)

theorem Balanced.continuous (ht : Balanced T D) :
    ∀ x ∈ band D, ContinuousAt T x :=
  (ht _ (velocity_smooth 1) (killing 1)).continuous

theorem within_band (hd : 0 < D) {x : Point 2} (hx : x ∈ Source.Flux.Pole.region D D) : x ∈ band D :=
  ⟨by linarith only [hx.1,hd],by linarith only [hx.2,hd]⟩

theorem slope (hd : 0 < D) {x : Point 2} (hx : x ∈ tsupport (fderiv ℝ (enlarge D))) :
    x ∈ Source.Flux.Pole.region D D :=
  ⟨enlarge_slope hd hx,enlarge_bound hd (tsupport_fderiv_subset ℝ hx)⟩

theorem shift_band (ha : ‖a‖ < D/4) {x : Point 2} (hx : x ∈ Source.Flux.Pole.region D D) :
    x-a ∈ band D := by
  have hd := (norm_nonneg a).trans_lt ha
  exact ⟨by linarith only [hx.1,ha,norm_le_norm_sub_add x a],
    by linarith only [hx.2,ha,hd,norm_sub_le x a]⟩

theorem translate_killing (h : Killing V) (a : Point 2) :
    Killing (fun x => V (x+a)) := by
  intro x
  obtain ⟨d,hd⟩ := h (x+a)
  refine ⟨d,fun i j => ?_⟩
  unfold Stress.WardFlux.jac
  rw [fderiv_comp_add_right (f := fun x => V x i),fderiv_comp_add_right (f := fun x => V x j)]
  exact hd i j

private def cut (D : ℝ) (a x : Point 2) := enlarge D (x+a)

private theorem cut_smooth (D : ℝ) (a : Point 2) : ContDiff ℝ ∞ (cut D a) :=
  (enlarge_smooth D).comp (contDiff_id.add contDiff_const)

private theorem cut_bound (hd : 0 < D) (ha : ‖a‖ < D/4) {x : Point 2}
    (hx : x ∈ tsupport (cut D a)) : ‖x‖ ≤ 2*(2*D) := by
  have hh : x+a ∈ tsupport (enlarge D) := by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (((continuous_id.add continuous_const).tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)) hx
  have hl := norm_sub_le (x+a) a
  rw [add_sub_cancel_right] at hl
  linarith only [hl,ha,enlarge_bound hd hh,hd]

private theorem cut_one (hd : 0 < D) (ha : ‖a‖ < D/4) {x : Point 2} (hx : ‖x‖ < 3*D/4) :
    cut D a =ᶠ[𝓝 x] fun _ => 1 :=
  ((continuous_id.add continuous_const).tendsto x).eventually
    (enlarge_one hd (by change ‖x+a‖ < D; linarith only [hx,ha,norm_add_le x a]))

private theorem cut_support (hd : 0 < D) (ha : ‖a‖ < D/4) {x : Point 2}
    (hx : x ∈ tsupport (fderiv ℝ (cut D a))) : x ∈ band D := by
  refine ⟨?_,cut_bound hd ha (tsupport_fderiv_subset ℝ hx)⟩
  by_contra! h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [(cut_one hd ha h).eventually_nhds] with y hy
  rw [Filter.EventuallyEq.fderiv_eq hy,fderiv_const_apply,Pi.zero_apply]

theorem move (ht : Balanced T D) (hd : 0 < D) (ha : ‖a‖ < D/4)
    (hv : ContDiff ℝ ∞ V) (hk : Killing V) :
    charge (fun x => T (x-a)) V (enlarge D) =
      charge T (fun x => V (x+a)) (enlarge D) := by
  let W := fun x => V (x+a)
  have hw : ContDiff ℝ ∞ W := hv.comp (contDiff_id.add contDiff_const)
  have hm := ht W hw (translate_killing hk a)
  have hc : HasCompactSupport (cut D a) := (isCompact_closedBall 0 (2*(2*D))).of_isClosed_subset
    (isClosed_tsupport _) fun _ hx => Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le (cut_bound hd ha hx))
  have he : charge (fun x => T (x-a)) V (enlarge D) = charge T W (cut D a) := by
    rw [charge,charge,← integral_add_right_eq_self _ a]
    exact integral_congr_ae (.of_forall fun x => by
      have hd' : fderiv ℝ (cut D a) x = fderiv ℝ (enlarge D) (x+a) :=
        fderiv_comp_add_right (f := enlarge D) a
      simp only [density,W,add_sub_cancel_right,hd'])
  rw [he]
  apply sub_eq_zero.mp
  have hi := integrable_density hw.continuous (cut_smooth D a) hc fun _ hx =>
    hm.continuous _ (cut_support hd ha hx)
  have hj := integrable_density hw.continuous (enlarge_smooth D) (enlarge_compact hd) fun _ hx =>
    hm.continuous _ (within_band hd (slope hd hx))
  rw [← (charge_sub (cut_smooth D a) (enlarge_smooth D) hi hj).2]
  refine hm.zero ((cut_smooth D a).sub (enlarge_smooth D)) (hc.sub (enlarge_compact hd)) ?_
  intro x hx
  constructor
  · by_contra! h
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [cut_one hd ha h,enlarge_one hd (by linarith only [hd,h] : ‖x‖ < D)] with y h₁ h₂
    exact (congrArg₂ (· - ·) h₁ h₂).trans (sub_self _)
  rcases tsupport_sub _ _ hx with h|h
  · exact cut_bound hd ha h
  linarith only [enlarge_bound hd h,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
