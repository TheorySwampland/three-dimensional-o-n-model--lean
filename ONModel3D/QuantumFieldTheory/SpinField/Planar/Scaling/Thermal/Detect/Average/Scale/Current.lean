module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current

/-! The exponent and comparison constant apply to every row up to its correlation length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Equator.Window.Ramp.Budget.Plan.Scale (State)

theorem growth_of_current (ht : Current.BoundedTwist) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 1 ≤ C ∧
      ∀ (β : ℝ) (ν : State), Row β ν → ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 →
        Growth β ν α C R := by
  obtain ⟨α,C,ha,hs,hC,h⟩ := Infrared.Panel.White.Power.rows_of_current ht
  refine ⟨α,C,ha,hs,hC,?_⟩
  intro β ν hν R hm
  have a := h β hν.band R hm
  rw [← hν.state] at a
  exact ⟨hν,ha,hs,hC,a.density,a.magnetic,a.gain,a.harmonic⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
