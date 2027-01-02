module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Selected

/-! Retain the sampled analytic order on intermediate prefixes without charging the terminal budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed

open Reference Finset Filter Metric
open Acceleration.Register
open Translation.Packet (packets mem_packets grid seedRegister remaining outside)
open Translation.Attach (starts)
open Shield.Final.Fair (SlotIndex degree append payment)
open Shield.Final.Direct (Prefix Route)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {Z : Tilt A}
    {m N : ℕ} {H s : ℝ} {hH : 0 ≤ H}
    {U : ℕ → Finset Site} {X M W : Finset Site} {T : Finset (Finset Site)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {J : Finset Site → Finset SlotIndex → ℂ → ℂ}
    {y : Finset Site → ℝ → Finset SlotIndex → ℂ} {l : Filter ℝ}

variable {B C D κ : ℝ} {V : Finset SlotIndex} {f : ℝ → ℂ}

variable {s' : ℝ}

theorem extend_paid (hv : ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 s) ∧ (∀ᶠ t : ℝ in l, g t = f t) ∧
    ∀ z ∈ ball (0:ℂ) s, ‖g z‖ ≤ B * (κ^W.card * (‖z‖^degree V * payment C D V))) :
    ∃ g, Extension l s (degree V) f g ∧
      ∀ z ∈ ball (0:ℂ) s, ‖g z‖ ≤ B * (κ^W.card * (‖z‖^degree V * payment C D V)) := by
  obtain ⟨g,hd,he,hb⟩ := hv
  refine ⟨g,⟨hd,he,B*(κ^W.card*payment C D V),fun z hz => (hb z hz).trans_eq ?_⟩,hb⟩
  ac_rfl

theorem select_extension
    (hp : ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
      Prefix m H U N (M ∪ W) V → ∃ g, Extension l s (degree V) (fun t => y W t V) g) :
    Selected m U N Z hH M l s y := by
  intro W hw V hv
  have h := hp W hw V hv
  unfold rows entry
  rw [dite_eq_left h]
  exact h.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
