module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Balance

/-! The compact part plus the large-radius window agrees with the
prescribed clock near each active label and vanishes throughout a
neighborhood of the central box. -/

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
open Shell.Flow (coefficient chart total inner_fixed fixed agreement)
open Stress.Fixed.Gap.Visitor (traction_continuous traction_zero rim rim_subset outside_rim)
open Stress.Geometry (radius_smul)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}
variable {ρ t : ℝ} {S : Finset (Point 2)} {G : Slots → ℝ → ℝ} {s : Slots}

structure Test (S : Finset (Point 2)) (ρ t : ℝ) (g : RealTest) : Prop where
  compact : HasCompactSupport ⇑g
  center : ∀ x : Point 2, ‖x‖ ≤ 41 → ∀ᶠ y in 𝓝 x, g y = 0
  outer : ∀ᶠ y in 𝓝 (point ρ t), g y = ρ⁻¹
  stored : ∀ x ∈ S, ∀ᶠ y in 𝓝 (chart ρ t x), g y = ρ⁻¹ * base x

theorem near_one (hr : 0 < R) (hR : 200 < R)
    (hu : ‖u‖ ≤ 90) : ∀ᶠ y in 𝓝 u, window 0 hr y = 1 := by
  refine window_one hr ?_
  rw [sub_zero]
  exact (Collision.Ring.radius_le_two_norm _).trans_lt (by linarith)

theorem flat_window (h : Ready ρ t) (hs : Inside s) (hr : 0 < R)
    (hR : 200 < R) (hp : radius (point ρ t) < R) :
    Flat (Packing.sites s) ρ t (window 0 hr) :=
  ⟨scaled_compact _ hr,fun _ hx => ⟨1,near_one hr hR (by linarith)⟩,
    ⟨1,window_one hr (by rwa [sub_zero])⟩,
    fun x hx => ⟨1,near_one hr hR (between h (hs x hx)).2.le⟩⟩

theorem test (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) (hr : 0 < R) (hR : 200 < R) (hp : radius (point ρ t) < R) :
    Test (Packing.sites s) ρ t (core h (Packing.sites s) + ρ⁻¹ • window 0 hr) := by
  refine ⟨(core_compact h _).add ((scaled_compact _ hr).smul_left (f := fun _ => ρ⁻¹)),
    fun x hx => ?_,?_,fun x hx => ?_⟩
  · filter_upwards [near_one hr hR (by linarith : ‖x‖ ≤ 90),
      (continuous_norm.tendsto x).eventually_lt_const (by linarith : ‖x‖ < 59)] with y hy hz
    rw [add_apply,smul_apply,smul_eq_mul,core_apply,coeff_inside h hz.le,hy]
    ring
  · filter_upwards [window_one (x := point ρ t) (p := 0) hr (by rwa [sub_zero]),
      (continuous_norm.tendsto _).eventually_const_lt (point_far hρ ht)] with y hy hz
    rw [add_apply,smul_apply,smul_eq_mul,core_apply,coeff_outside h hz.le,hy]
    ring
  filter_upwards [near_one hr hR (between h (hs x hx)).2.le,coeff_near h hx (hs x hx)] with y hy hz
  rw [add_apply,smul_apply,smul_eq_mul,core_apply,hz,hy]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
