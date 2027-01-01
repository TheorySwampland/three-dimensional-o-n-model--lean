module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Spatial

/-! Spatial structure of the low data before adjoining the higher support observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

structure OnSites {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (m : ℕ)
    (d : Data (Sheet Site E) (Sheet Site L)) : Prop where
  project : ∀ j, ∃ q : E →L[ℝ] L, d.Q j = repeatAlong id q
  insert : ∀ j, ∃ s : L →L[ℝ] E, d.S j = repeatAlong id s
  menu : ∃ c : L →L[ℝ] E, d.J = repeatAlong id c
  back : ∀ j, ∃ r : L →L[ℝ] L, d.R j = repeatAlong (lattice m).parent r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
