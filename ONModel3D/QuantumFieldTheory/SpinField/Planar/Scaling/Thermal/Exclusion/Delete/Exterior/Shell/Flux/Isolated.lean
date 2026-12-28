module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Label

/-! The same fixed radial profile at arbitrarily small radius is an
isolating test for each label, including the moving exterior point. -/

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
open Stress.WardFlux (jac specialField special_smooth)
open Stress.WardFlux.Single (Killing)
open Stress.Fixed.Construction.Response (transpose_integrable)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}
variable {ρ t : ℝ} {S : Finset (Point 2)} {G : Slots → ℝ → ℝ} {s : Slots}
variable {i j : Label S}

theorem isolated (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) (i : Label (Packing.sites s)) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a,
      Isolated (Packing.sites s) ρ t i (window (center ρ t i) ha) := by
  have hh : Tendsto (fun a : ℝ => 2*a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using!
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul (2:ℝ)
  have hv : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ j : Label (Packing.sites s), i ≠ j →
      2*a < radius (center ρ t j - center ρ t i) := by
    refine eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ hn => False.elim (hn he)
    have hn := sub_ne_zero.mpr ((center_injective h hρ ht hs).ne (Ne.symm he))
    exact (hh.eventually_lt_const (Stress.Geometry.radius_pos hn)).mono fun _ hy _ => hy
  filter_upwards [hv,hh.eventually_lt_const (sub_pos.mpr (center_far h hρ ht hs i))]
    with a hv' hh' ha
  refine ⟨scaled_compact _ ha,fun x hx => window_zero ha ?_,fun j => ?_⟩
  · have he := abs_le.mp (abs_norm_sub_norm_le x (center ρ t i))
    have hl : 2*a < ‖x-center ρ t i‖ := by linarith only [he.1,hx,hh']
    exact hl.trans_le (Collision.norm_le_radius _)
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact Stress.Fixed.Gap.Visitor.Global.window_center _ ha
  rw [ite_eq_right he]
  exact window_zero ha (hv' _ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
