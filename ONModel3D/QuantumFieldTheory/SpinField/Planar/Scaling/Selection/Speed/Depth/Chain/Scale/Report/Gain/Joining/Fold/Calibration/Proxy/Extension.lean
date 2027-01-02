module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Power

/-! Choose a single extension for each frozen entry at a fixed radius, before choosing the price of a smaller test. -/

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

def Extension (l : Filter ℝ) (s : ℝ) (n : ℕ) (f : ℝ → ℂ) (g : ℂ → ℂ) :=
  DifferentiableOn ℂ g (ball 0 s) ∧ (∀ᶠ t : ℝ in l, g t = f t) ∧
    ∃ D : ℝ, ∀ z ∈ ball (0:ℂ) s, ‖g z‖ ≤ D * ‖z‖^n

def entry (l : Filter ℝ) (s : ℝ) (n : ℕ) (f : ℝ → ℂ) :=
  if h : ∃ g, Extension l s n f g then h.choose else fun _ => 0

theorem chosen (hv : ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 s) ∧ (∀ᶠ t : ℝ in l, g t = f t) ∧
    ∀ z ∈ ball (0:ℂ) s, ‖g z‖ ≤ B * (κ^W.card * (‖z‖^degree V * payment C D V))) :
    Extension l s (degree V) f (entry l s (degree V) f) := by
  have hx : ∃ g, Extension l s (degree V) f g := by
    obtain ⟨g,hd,he,hb⟩ := hv
    refine ⟨g,hd,he,B*(κ^W.card*payment C D V),fun z hz => (hb z hz).trans_eq ?_⟩
    ac_rfl
  rw [entry,dite_eq_left hx]
  exact hx.choose_spec

def rows (l : Filter ℝ) (s : ℝ) (y : Finset Site → ℝ → Finset SlotIndex → ℂ)
    (W : Finset Site) (V : Finset SlotIndex) :=
  entry l s (degree V) (fun t => y W t V)

def marked (m : ℕ) (Z : Tilt A) (hH : 0 ≤ H) (M : Finset Site) (l : Filter ℝ)
    (s : ℝ) (y : Finset Site → ℝ → Finset SlotIndex → ℂ) :=
  sheet m Z hH M (rows l s y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
