module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Horizontal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Horizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a common scale beyond which horizontal costs decay uniformly in the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Horizontal

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained Equator.Loop.Time.Retained.Horizontal
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse
open Leakage (labels edge)

variable {α : ℝ}

theorem bound (hI : Input) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ τ : Length.Band, ∀ n : ℕ, n₀ ≤ n →
      ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → (n:ℝ)^(7/8:ℝ) ≤ (n:ℝ)*w →
        ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ t A : ℝ, Budget (Surface.entropy τ) α p t A →
          Estimate α t (fun s => ∫ x in labels, edge (Surface.entropy τ) n w s x)
            (C * (n:ℝ)^(-(1/2):ℝ) * A) := by
  obtain ⟨D,hD,hpair⟩ := Drift.Bound.pair hI
  obtain ⟨C,k,hC,hupper⟩ := Drift.Retained.Upper.bound hI ha ha'
  refine ⟨17*(32+C)+D,max 2 k,by positivity,?_⟩
  intro τ n hn w hw hnw hw' p hp t A h
  obtain ⟨hn₂,hnk⟩ := max_le_iff.mp hn
  obtain ⟨V,hm,hv,hu,hj⟩ := hupper τ n hnk
  have hh := log_pos (by linarith only [hnw] : 1 < (n:ℝ)*w*(1/16))
  have hh' := log_le_log (by linarith only [hnw] : 0 < (n:ℝ)*w*(1/16))
    (show (n:ℝ)*w*(1/16) ≤ (n:ℝ)*w*(1/12) by linarith only [hnw])
  have hl := hh.trans_le hh'
  have hq := lateral hI τ ha hp h (hpair τ) hn₂ hnw rfl rfl hl hh hm hv hu (hj p hp t A h)
  exact hq.relax (collect ha ha' hn₂ hw rfl hl hh hh' hw' hC hD h.one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Horizontal
end
