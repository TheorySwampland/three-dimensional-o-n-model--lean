module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Deform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Collar
import Mathlib.Tactic.Linarith

/-! Conservation between the original wall and a smaller,
independently oriented shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Metric
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.WardFlux (specialField special_smooth)
open Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open scoped Topology ContDiff

open Radial.Cylinder (Flat integrable_density charge_sub)
open Radial.Forecast.Experiment (enlarge_bound)

variable (ρ : CubeAction) {d D : ℝ} {x : Point 2} {T : Point 2 → Tensor}
    {V : Point 2 → Point 2}

def region (d D : ℝ) := {x : Point 2 | d ≤ ‖x‖ ∧ ‖x‖ ≤ 2*D}

theorem shell_bound (hd : 0 < d) (hx : x ∈ tsupport (shell ρ d)) : ‖x‖ ≤ 2*d := by
  rw [← symm_norm ρ x]
  apply enlarge_bound hd
  by_contra h
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (((frame ρ).symm.continuous.tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)) hx

theorem shell_compact (hd : 0 < d) : HasCompactSupport (shell ρ d) :=
  (isCompact_closedBall 0 (2*d)).of_isClosed_subset (isClosed_tsupport _)
    fun _ hx => mem_closedBall.mpr ((dist_zero_right _).trans_le (shell_bound ρ hd hx))

theorem shell_one (hd : 0 < d) (hx : ‖x‖ < d) : shell ρ d =ᶠ[𝓝 x] fun _ => 1 :=
  ((frame ρ).symm.continuous.tendsto x).eventually (enlarge_one hd (by rwa [symm_norm]))

theorem shell_slope (hd : 0 < d) (hx : x ∈ tsupport (fderiv ℝ (shell ρ d))) : d ≤ ‖x‖ := by
  by_contra! h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [(shell_one ρ hd h).eventually_nhds] with y hy
  rw [Filter.EventuallyEq.fderiv_eq hy,fderiv_const_apply,Pi.zero_apply]

theorem shell_support (hd : 0 < d) (hD : d ≤ D)
    (hx : x ∈ tsupport (fderiv ℝ (shell ρ d))) : x ∈ region d D :=
  ⟨shell_slope ρ hd hx,(shell_bound ρ hd (tsupport_fderiv_subset ℝ hx)).trans
    (by linarith)⟩

theorem difference_support (hd : 0 < d) (hD : d ≤ D)
    (hx : x ∈ tsupport (enlarge D - shell ρ d)) : x ∈ region d D := by
  constructor
  · by_contra! h
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [enlarge_one (hd.trans_le hD) (h.trans_le hD),shell_one ρ hd h] with y h₁ h₂
    exact (congrArg₂ (· - ·) h₁ h₂).trans (sub_self _)
  rcases tsupport_sub _ _ hx with h|h
  · exact enlarge_bound (hd.trans_le hD) h
  exact (shell_bound ρ hd h).trans (by linarith)

theorem sweep (hd : 0 < d) (hD : d ≤ D) (hV : Continuous V) (h : Flat T V (region d D)) :
    charge T V (enlarge D) = charge T V (shell ρ d) := by
  have h₀ := hd.trans_le hD
  have hi := integrable_density hV (enlarge_smooth D) (enlarge_compact h₀) fun y hy =>
    h.continuous y ⟨hD.trans (enlarge_slope h₀ hy),enlarge_bound h₀ (tsupport_fderiv_subset ℝ hy)⟩
  have hj := integrable_density hV (shell_smooth ρ d) (shell_compact ρ hd) fun y hy =>
    h.continuous y (shell_support ρ hd hD hy)
  apply sub_eq_zero.mp
  rw [← (charge_sub (enlarge_smooth D) (shell_smooth ρ d) hi hj).2]
  exact h.zero ((enlarge_smooth D).sub (shell_smooth ρ d))
    ((enlarge_compact h₀).sub (shell_compact ρ hd)) fun _ => difference_support ρ hd hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
