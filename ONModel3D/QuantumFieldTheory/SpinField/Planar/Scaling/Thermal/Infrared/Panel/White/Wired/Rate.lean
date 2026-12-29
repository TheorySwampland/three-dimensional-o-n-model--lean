module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

/-! The aligned harmonics and the reference legs are at the temperature
of the current row. The window condition is imposed on its outer radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open NonGaussian.Qualification (amplitude)
open Thermal.Length

def Rate (K H : ℝ) : Prop :=
  ∀ β : Band, ∀ o : Site, ∀ s d : ℕ, 1 ≤ s → s ≤ d → (d:ℝ)*m β ≤ 1 →
    ∀ μ : Plan.Scale.State,
      4*Relay.harmonic β μ (move o (box d)) (move o (box s)) 1 ≤
        K * Plan.Scale.leg (XY.freeState β) d / Plan.Scale.leg (XY.freeState β) s ∧
      Relay.harmonic β μ (move o (box d)) (move o (box s)) 2 ≤
        H * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
