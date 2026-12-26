module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Collision

/-! A separated-point estimate before any two labels are identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation

def Close (δ : ℝ) (P X : List (Point 2)) :=
  List.Forall₂ (fun p x => dist p x < δ) P X

def Estimate (ν : State) (z : UnitFn) (X Y : List (Point 2)) (c ε : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ P N, (P ++ N).Nodup → Close δ P X → Close δ N Y →
    |Spot.list ν z P N - c| ≤ ε

def Readout (ν : State) (z : UnitFn) (X Y : List (Point 2)) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Estimate ν z X Y c ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
