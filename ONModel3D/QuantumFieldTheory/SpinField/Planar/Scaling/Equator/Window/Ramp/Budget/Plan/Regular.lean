module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

/-! A single large-ratio threshold for all visits, in the full field
and in finite free volumes. The parameters are fixed before choosing
an initial panel or a realization of the thinning process. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter Scale StatisticalMechanics
open Trial.Relay (FirstRate SecondRate)
open Trial.Relay.Collar (Estimates)

variable {ν : State} {α C E F γ K H : ℝ} {J : ℕ}

theorem regular_of_rates (a : Growth ν α C) (b : Bridge.Calibration ν E F γ)
    (ht : Current.BoundedTwist) (hh : 0 < step J) (hk : 1 ≤ K) (hH : 0 ≤ H)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → SecondRate ν o l d H)
    (he : ∀ p : ℕ, Even p → p ≠ 0 → ∃ A B : ℝ, Estimates ν p A B)
    (U : ℝ) : Regular ν α C J U := by
  have hc := Trial.Relay.Collar.eventually_ready a.pos hh ht hk hH h₁ h₂ he C
  obtain ⟨D,hD,hd⟩ := Row.square a
  apply regular_of_collar a.pos hh hk hc
  filter_upwards [Trial.Substitute.eventually_threshold a.pos hh (Row.cost E C D)] with N h
  intro R c S J₀ V P μ B X Z Y₀ Y t g hα hC hJ p hw hμ hv _ hx hz hl _ q
  refine Row.stability b hD hd p q hμ hw hv hx hl hz ?_
  rw [hα,hC,hJ]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
