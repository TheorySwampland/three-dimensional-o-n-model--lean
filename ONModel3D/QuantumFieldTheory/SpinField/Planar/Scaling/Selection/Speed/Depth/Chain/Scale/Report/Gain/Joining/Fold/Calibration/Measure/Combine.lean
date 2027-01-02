module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reconstruct the marked exterior transfers from the actual pin trials for a scaled test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Shield.Final.Fair (degree payment)
open Shield.Final.Direct (Exact Delivered physical_bill)
open Attach (starts)
open Normalize (strip)
variable {D C₀ : ℝ} {G₀ : ℂ → Finset Site → ℂ} {α₀ : ℝ → ℂ}

open Shield.Final.Direct (combine_restored Prefix)
open Shield.Final.Fair (SlotIndex)
open Monomial (combine conditioned)
open Packet (scaled price)
variable {L₀ : (↥M → A) → ℂ → Finset Site → ℂ}
    {D₀ k₀ K h₀ : ℝ}

theorem combined (hd : Z.Disk δ K) (ht : t ∈ ball (0:ℂ) δ)
    (hp : M.card ≤ p) (hf : Reads M F) (hW : W ⊆ U 1)
    (ht₀ : t ≠ 0) (hκ : 0 ≤ κ)
    (hB : 4 * (pinCount A p * D₀) ≤ B) (hD₀ : 0 ≤ D₀)
    (hf₀ : ∀ w, Restores (U 1) t (L₀ w) (strip (L₀ w) t))
    (h : ∀ w, ∃ J, Exact m H U t N (M ∪ W) (inserted (strip (L₀ w) t) W) J ∧
      ∀ V, Delivered m H U N (M ∪ W) V →
        ‖J V‖ ≤ D₀ * Translation.Packet.price B ρ a * (κ^W.card * (‖t‖^degree V * payment C D V))) :
    ∃ J, Exact m H U t N (M ∪ W)
      (inserted (unpriced (combine Z M (Translation.Packet.scaled B ρ a F) L₀) t) W) J ∧
      ∀ V, Delivered m H U N (M ∪ W) V →
        ‖J V‖ ≤ (B/4*κ^W.card) * (‖t‖^degree V * payment C D V) := by
  choose R hR hV using h
  let w := pinWeight Z M (Translation.Packet.scaled B ρ a F) t
  refine ⟨_,combine_restored w ht₀ (unpriced_restores _ _ ht₀)
    (fun p => strip (L₀ p) t) hf₀ (fun _ => rfl) hW R hR,?_⟩
  intro V hdel
  have he : 0 ≤ κ^W.card * (‖t‖^degree V * payment C D V) := by
    unfold payment
    positivity
  refine (pin_estimate hd ht hp hf B ρ a hD₀ he (fun p => R p V) (fun p => hV p V hdel)).trans ?_
  rw [mul_assoc (B/4)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hB]) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
