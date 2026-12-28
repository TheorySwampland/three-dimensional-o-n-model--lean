module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices

/-! Uniformly distributed negative endpoints for a list of positive charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad

open NonGaussian.Relative.Weak (State)
open NonGaussian.Bridge.Arm (labels)

/-- Each negative leg is summed independently, without dividing the sum by the volume. -/
def Bound (J : State) (D : Finset Site) (X : List Site) (b : ℝ) : Prop :=
  (b * (D.card:ℝ))^X.length ≤
    ∑ a : Fin X.length → ↥D, J.read (labels X / labels (List.ofFn fun i => (a i).val))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad
end
