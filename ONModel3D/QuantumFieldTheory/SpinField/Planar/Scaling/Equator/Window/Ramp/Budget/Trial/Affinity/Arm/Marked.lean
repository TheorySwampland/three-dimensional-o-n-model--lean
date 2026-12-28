module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged.Definition

/-! Control the two sign rows with arbitrary fixed signs at their marked representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist MeasureTheory
open Stress.Fixed.Gap.Arm.Uncolored
open Stress.Fixed.Construction.WallGate

def Marked (δ : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {f g : V → V} {i j : V},
    Disjoint S T → Separate S T x y J → 0 ≤ J →
    Orbit S T (graphWeight x y J) δ → Orbit T S (graphWeight x y J) δ →
    Condition S T x y J (δ^2) → Condition T S x y J (δ^2) →
    (∀ k ∈ S, f k ∈ S) → (∀ k ∈ T, g k ∈ T) → i ∈ S → j ∈ T →
    ∀ (a b : V → Circle) (z : Circle) (c d : Bool),
      let W := graphWeight x y J
      let Z := ∫ w, W w ∂XY.product V
      let P := ∑ r : V → Bool with r i = c, ∑ s : V → Bool with s j = d,
        Affinity.even S T (graphWeight x y (outside (S ∪ T) x y J))
          (orient f a r) (Affinity.spin z (orient g b s))
      let Q := (∑ r : V → Bool with r i = c,
        pinned S (graphWeight x y (outside S x y J)) (orient f a r)) *
        (∑ s : V → Bool with s j = d,
          pinned T (graphWeight x y (outside T x y J)) (orient g b s))
      |P * Z - Q| ≤ 64 * δ^2 * Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
