module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cutoff and arm coefficient can be chosen before the temperature of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}

open Equator.Loop.Time.Solo (mask signal)

theorem bound (hI : Input) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ τ : Length.Band, ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ ε ∈ Ioc (0:ℝ) 1, ∀ C₀ ≥ (0:ℝ),
      C₀ * (p + ε^(1/12:ℝ)) ≤ 1/2 → ∀ v ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
        smooth α (arm (Surface.entropy τ) v) t ≤
          (1+C*(ε^(3/200:ℝ)/v))*smooth α (signal (Surface.entropy τ) (mask C₀ p ε)) t +
            C*(ε^(3/200:ℝ)/v) := by
  obtain ⟨Q,h⟩ := rule hI ha ha'
  have hQ := (price_pos Q).le
  refine ⟨2*price Q,by positivity,fun τ p hp ε he C₀ hC hc v hv t => ?_⟩
  specialize h τ
  have hm := Drift.Solo.mask_lower hI τ ha hC hp.1 he hc t
  refine account hQ (div_nonneg (rpow_nonneg he.1.le _) hv.1.le) hm ?_
  have hs := Drift.Retained.Compare.soft hI τ ha hp he hC hc hv.1 (h.positive he) t
  rw [add_assoc] at hs
  exact hs.trans (add_le_add le_rfl (payment hI τ ha h hp he hv t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained
end
