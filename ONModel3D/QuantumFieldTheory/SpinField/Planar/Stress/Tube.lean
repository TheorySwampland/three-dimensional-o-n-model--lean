module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-! Free-angle wiring, aligned joint-density bounds, and the thin-tube
deletion estimate on finite three-dimensional XY graphs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

/-- Uniformly bounded standard twists make separated tube deletions
arbitrarily cheap as the relative tube width tends to zero. -/
theorem thinDeletion (ht : Current.BoundedTwist) : ThinDeletion :=
  thinDeletion_of_smallCross (Thin.smallCross ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
