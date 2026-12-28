module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Window

/-! Subtract the constant value at infinity from the transported
coefficient. Its remaining compact scalar test retains precisely the
derivative needed at every point of the transition shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff
open Critical
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.Fixed.Gap.Visitor (pulse unitShell compact_unitShell)
open Stress.Fixed.Shell.Visitor (physical physical_local)
open QFTInfra.CFT
open Stress.Fixed.Gap.Visitor (traction)
open Stress.Fixed.Gap.Visitor.Global (window window_one window_zero scaled_compact
  scaled_smooth pulse_trace traction_scale off_shell)
open Shell.Flow (work stress Ready Physical)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}
variable {ρ t : ℝ} {S : Finset (Point 2)} {G : Slots → ℝ → ℝ} {s : Slots}
open Shell.Flow (coefficient chart total inner_fixed fixed agreement)

variable (h : Ready ρ t)
include h

theorem coeff_inside {x : Point 2} (hx : ‖x‖ ≤ 59) (S : Finset (Point 2)) :
    coefficient S ρ t x = 0 := by
  have he := h.close.left x
  rw [inner_fixed (by linarith : ‖x‖ ≤ 60)] at he
  rw [coefficient,Function.comp_apply,he,inside hx]

theorem coeff_outside {x : Point 2} (hx : 90 ≤ ‖x‖) (S : Finset (Point 2)) :
    coefficient S ρ t x = 1 := by
  have he := h.close.left x
  rw [fixed hx] at he
  rw [coefficient,Function.comp_apply,he,outside (by linarith : 71 ≤ ‖x‖)]

theorem coeff_near {x : Point 2} (hx : x ∈ S) (hr : x ∈ region (Point 2)) :
    coefficient S ρ t =ᶠ[𝓝 (chart ρ t x)] fun _ => base x := by
  have ht := h.close.inverse_smooth.continuous.tendsto (total (t*ρ⁻¹) x)
  rw [h.close.left,(agreement hr ρ t).self_of_nhds] at ht
  exact ht.eventually (near_site hx)

theorem core_compact (S : Finset (Point 2)) :
    HasCompactSupport (fun x => ρ⁻¹ * (coefficient S ρ t x - 1)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 90)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hn => hx (by dsimp only; rw [coeff_outside h hn.le,sub_self,mul_zero])

def core (h : Ready ρ t) (S : Finset (Point 2)) : RealTest :=
  (core_compact h S).toSchwartzMap (contDiff_const.mul ((h.coefficient_smooth S).sub contDiff_const))

theorem core_apply (S : Finset (Point 2)) (x : Point 2) :
    core h S x = ρ⁻¹ * (coefficient S ρ t x - 1) := rfl

theorem core_derivative (S : Finset (Point 2)) (x : Point 2) (i : Fin 3) :
    Stress.wardPartial ℝ i (core h S) x = ρ⁻¹ * Flow.direction S ρ t x i := by
  have hd := (h.coefficient_smooth S).differentiable (by simp) x
  have he := (hd.hasFDerivAt.sub_const (1:ℝ)).const_mul ρ⁻¹
  rw [Stress.wardPartial_apply]
  exact DFunLike.congr_fun he.fderiv (axis i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
