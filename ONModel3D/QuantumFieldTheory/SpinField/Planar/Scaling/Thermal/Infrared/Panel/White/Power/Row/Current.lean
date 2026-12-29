module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Result

/-! Uniform exponent margins from the bounded-twist estimate.
The marked bridge bound supplies the strict second harmonic for
the very same rows as the two other estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open NonGaussian StatisticalMechanics.PhaseDiagram

theorem rows_of_current (ht : Current.BoundedTwist) :
    ∃ α B : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 1 ≤ B ∧
      ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ, (R:ℝ)*m β ≤ 1 →
        Row (XY.freeState β) α B R := by
  obtain ⟨_,_,hθ,hL,hs⟩ := Aperture.Mark.power ht
  exact rows_of_twist ht hs hθ hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
