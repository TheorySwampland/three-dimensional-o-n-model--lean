module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Test

/-! Remove the large cutoff from a compact Ward identity. Every
finite cutoff yields the same scalar derivative, and the genuine
remote measurements make the boundary flux tend to zero. -/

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

def Law (G : Slots → ℝ → ℝ) (s : Slots) (ρ t : ℝ) (Q : Point 2 → Tensor) : Prop :=
  ∀ g : RealTest, Test (Packing.sites s) ρ t g →
    HasDerivAt (G s) (∫ x, density Q g x) t

theorem decompose (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) (hr : 0 < R) (hR : 200 < R) (hp : radius (point ρ t) < R)
    (hq : stress Q) (hc : Clear Q (Packing.sites s) ρ t) :
    (∫ x, density Q (core h (Packing.sites s) + ρ⁻¹ • window 0 hr) x) =
      (∫ x, work Q (Flow.field (Packing.sites s) ρ t) x) +
        ρ⁻¹ * (R^4 * ∫ u in unitShell, wave Q R u) := by
  simp only [density_add]
  rw [integral_add ((compact_flat h hρ ht hs).integrable hc)
    (((flat_window h hs hr hR hp).integrable hc).const_mul _),
    integral_const_mul,window_flux hq hr]
  exact congrArg (· + _) (integral_congr_ae (.of_forall (core_density h hq _)))

theorem Law.action (hl : Law G s ρ t Q) (h : Ready ρ t)
    (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) (hq : stress Q) (hc : Clear Q (Packing.sites s) ρ t)
    (hw : Current.BoundedTwist) (hd : Remote Q) :
    HasDerivAt (G s) (∫ x, work Q (Flow.field (Packing.sites s) ρ t) x) t := by
  let d := ∫ x, work Q (Flow.field (Packing.sites s) ρ t) x
  let F := fun R : ℝ => d + ρ⁻¹ * (R^4 * ∫ u in unitShell, wave Q R u)
  have he : ∀ᶠ R in atTop, HasDerivAt (G s) (F R) t := by
    filter_upwards [eventually_gt_atTop (200:ℝ),
      eventually_gt_atTop (radius (point ρ t))] with R hR hp
    have hr : 0 < R := by linarith
    exact (hl _ (test h hρ ht hs hr hR hp)).congr_deriv
      (decompose h hρ ht hs hr hR hp hq hc)
  have hi : Tendsto F atTop (𝓝 d) := by
    simpa only [mul_zero,add_zero] using ((hd.limit hw).const_mul ρ⁻¹).const_add d
  have hj : Tendsto F atTop (𝓝 (deriv (G s) t)) :=
    tendsto_const_nhds.congr' (he.mono fun _ hh => hh.deriv)
  obtain ⟨_,hb⟩ := he.exists
  exact hb.differentiableAt.hasDerivAt.congr_deriv (tendsto_nhds_unique hj hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
