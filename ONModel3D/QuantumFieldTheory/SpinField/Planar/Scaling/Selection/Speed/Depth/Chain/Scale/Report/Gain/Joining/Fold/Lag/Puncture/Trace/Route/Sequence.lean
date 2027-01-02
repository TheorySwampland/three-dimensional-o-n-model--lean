module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Estimate.End
import Mathlib.Tactic.Positivity

/-! The costs for the two physical families satisfy the lower-order recurrence with a single uniform transfer error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

open TreeJet (Model)
open Selection.Observation.Estimate
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site} {Q : Model (↥S → A)}
    {Y : ∀ d, Placed m N j d p → Ring A S} {N₁ γ : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}

variable {u : Placed m N j l p} {v : Placed m N j R p}

def cost (Y : ∀ d, Placed m N j d p → Ring A S) (Q : Model (↥S → A)) (γ : ℝ)
    (f g : Family Y u v) (i : Fin 2) : Estimate.Reading l R :=
  fun d h hd n => Wedge.previous Q (Y d (middle u v d h hd)).kernel n γ
    (f d h hd i) (g d h hd i)

def penalty (k : ℕ) (η K : ℝ) := 128*((k:ℝ)+1)*η*K^2

set_option maxHeartbeats 1800000 in
theorem sequence (s : Available w Q Y k L γ η M N₁)
    (hγ : 0 < γ) (he : 0 ≤ η) (hM : 0 ≤ M)
    {f g : Family Y u v}
    (hf : Bound Q k γ η Y X f L K B ν) (hg : Bound Q k γ η Y Z g L K B ν)
    (i : Fin 2) :
    Estimate.Sequence ν w.exponent L l R k M N₁ (M*w.W) B (penalty k η K)
      (cost Y Q γ f g i) := by
  refine ⟨fun _ _ _ => Wedge.previous_zero ..,?_⟩
  intro n hn d hd hR r hr hrd hrR
  have hh := s (middle u v r hr hrR) (middle u v d hd hR) hrd
  have ht := hh.recurrence hγ w.tolerance.le w.small he (positive w L r d) hM hn
    (hf r hr hrR).toTrial (hg r hr hrR).toTrial
    (hf d hd hR).toForecast (hg d hd hR).toForecast
    (hf r hr hrR).mass (hg r hr hrR).mass i
  dsimp only [contraction] at ht
  rw [Estimate.scaled] at ht
  rw [cost,Wedge.previous_succ]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
