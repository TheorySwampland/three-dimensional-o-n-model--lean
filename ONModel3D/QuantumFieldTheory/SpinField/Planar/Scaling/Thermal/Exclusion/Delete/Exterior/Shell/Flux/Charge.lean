module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Response

/-! The local surface charges, conservation and the distant lattice
readings yield the first derivative hierarchy for the whole motion. -/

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

def Charges (ρ : ℝ) (G : Slots → ℝ → ℝ) : Prop :=
  ∀ s, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ Q : Point 2 → Tensor,
    Conserved Q (Packing.sites s) ρ t ∧ Flow.Primary G s ρ t Q ∧
      Response G s ρ t Q ∧ Distant Q

theorem Charges.ward (h : Charges ρ G) (hw : Current.BoundedTwist) (hρ : 120 < ρ)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t) : Ward ρ G := by
  refine Family.ward ?_ hw hρ hr
  intro s hs t ht
  obtain ⟨Q,hq,hp,ha,hd⟩ := h s hs t ht
  exact ⟨Q,hq.tensor,hp,hq.clear,ha.law (hr t ht) hρ ht hs.2 hq,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
