module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Law

/-! One compact test law per configuration suffices for the full
ordered Ward hierarchy. The unspecified stress reading enters only
through separated points and original lattice comparisons. -/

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

def Distant (Q : Point 2 → Tensor) : Prop :=
  ∃ M > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ u ∈ unitShell, Reads Q R M u

theorem Clear.remote (hc : Clear Q (Packing.sites s) ρ t)
    (h : Ready ρ t) (hs : Inside s) (hd : Distant Q) : Remote Q := by
  obtain ⟨M,hM,h₀⟩ := hd
  refine ⟨M,hM,?_⟩
  filter_upwards [h₀,eventually_gt_atTop (200:ℝ),
    eventually_gt_atTop (2*‖point ρ t‖)] with R hR hr hp
  refine ⟨fun u hu => ?_,hR⟩
  have h₁ : 0 < R := by linarith
  have h₂ : R ≤ 2*‖R • u‖ := by
    refine le_trans ?_ (Collision.Ring.radius_le_two_norm _)
    rw [Stress.Geometry.interaction_radius,radius_smul h₁.le]
    exact le_mul_of_one_le_right h₁.le hu.1
  refine hc _ (by linarith) (fun he => ?_) fun x hx he => ?_
  · rw [he] at h₂
    exact hp.not_ge h₂
  rw [he] at h₂
  linarith only [h₂,hr,(between h (hs _ hx)).2]

structure Insertion (G : Slots → ℝ → ℝ) (s : Slots)
    (ρ t : ℝ) (Q : Point 2 → Tensor) : Prop where
  tensor : stress Q
  primary : Flow.Primary G s ρ t Q
  clear : Clear Q (Packing.sites s) ρ t
  compact : Law G s ρ t Q
  distant : Distant Q

def Family (ρ : ℝ) (G : Slots → ℝ → ℝ) : Prop :=
  ∀ s, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ Q, Insertion G s ρ t Q

theorem Family.ward (hf : Family ρ G) (hw : Current.BoundedTwist) (hρ : 120 < ρ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t) : Ward ρ G := by
  apply Flow.ward h
  intro s hs t ht
  obtain ⟨Q,hq⟩ := hf s hs t ht
  have hr := h _ ht
  refine ⟨Q,⟨hq.tensor,hq.primary,fun _ hx hn => hq.clear.continuous hr hρ ht hs.2 hx hn⟩,?_⟩
  exact hq.compact.action hr hρ ht hs.2 hq.tensor hq.clear hw
    (hq.clear.remote hr hs.2 hq.distant)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
