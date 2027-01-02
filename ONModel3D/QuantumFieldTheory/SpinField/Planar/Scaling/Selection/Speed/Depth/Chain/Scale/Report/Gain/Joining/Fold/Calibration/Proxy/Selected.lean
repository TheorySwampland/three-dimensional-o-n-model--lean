module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Extension

/-! Read analyticity, support order and the sampled initial coefficient from the same finite frozen entries. -/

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

def Selected (m : ℕ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (hH : 0 ≤ H) (M : Finset Site) (l : Filter ℝ) (s : ℝ)
    (y : Finset Site → ℝ → Finset SlotIndex → ℂ) :=
  ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
    Prefix m H U N (M ∪ W) V → Extension l s (degree V) (fun t => y W t V) (rows l s y W V)

theorem select (hp : ∀ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone, ∀ V,
    Prefix m H U N (M ∪ W) V → ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 s) ∧ (∀ᶠ t : ℝ in l, g t = y W t V) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖g z‖ ≤ B * (κ^W.card * (‖z‖^degree V * payment C D V))) :
    Selected m U N Z hH M l s y :=
  fun W hw V hv => chosen (W := W) (V := V) (hp W hw V hv)

variable (h : Selected m U N Z hH M l s y)

include h

theorem Selected.analytic (hu : U 1 = Z.zone) (hs : 0 < s) (hs' : s' ≤ s) :
    (∀ z ∈ ball (0:ℂ) s', Local z Z.zone (marked m Z hH M l s y)) ∧
    ∀ X ⊆ Z.zone, ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖marked m Z hH M l s y t X‖ ≤ C * ‖t‖^X.card := by
  refine ⟨?_,?_⟩
  · intro z hz
    exact regular (N := N) hu (fun W hw V hv => (h W hw V hv).1) z (ball_subset_ball hs' hz)
  intro X hx
  exact power (N := N) hu hs (fun W hw V hv => (h W hw V hv).2.2) hx

theorem Selected.initial_value (hu : U 1 = Z.zone) (hx : X ⊆ Z.zone) :
    ∀ᶠ t : ℝ in l, marked m Z hH M l s y t X = (t:ℂ)^(cluster m Z hH M X).card *
      y (cluster m Z hH M X) t (append ∅ 0 (residual m Z hH M X)) := by
  obtain ⟨W,hw,T,ht,rfl,_⟩ := decompose m hH M hx
  obtain ⟨hc,hr⟩ := recover hw ht
  rw [hc,hr]
  exact real_value (N := N) hu (fun W hw V hv => (h W hw V hv).2.1) hw ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy.Seed
end
