module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Definition

/-! A comparison on two sign tables, with the sign of one specified
representative on each side kept fixed. The two normalizing factors
omit the internal edges of their respective pinned regions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist MeasureTheory
open Stress.Fixed.Gap.Arm.Uncolored
open Stress.Fixed.Construction.WallGate

def Control (δ : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T I O : Finset V} {x y : E → V} {J : E → ℝ} {f g : V → V} {i j : V},
    Disjoint S T → Separate S T x y J → 0 ≤ J →
    Boundary S x y J I → Boundary T x y J O →
    Orbit S T (graphWeight x y J) δ → Orbit T S (graphWeight x y J) δ →
    Condition S T x y J (δ^2) → Condition T S x y J (δ^2) →
    (∀ k ∈ S, f k ∈ S) → (∀ k ∈ T, g k ∈ T) → i ∈ S → j ∈ T →
    ∀ (a b : V → Circle), Compatible I f a → Compatible O g b → ∀ z : Circle,
      let W := graphWeight x y J
      let Z := ∫ w, W w ∂XY.product V
      let P := ∑ r : V → Bool with r i = true, ∑ s : V → Bool with s j = true,
        Affinity.even S T (graphWeight x y (outside (S ∪ T) x y J))
          (flip f r a) (Affinity.spin z (flip g s b))
      let Q := (∑ r : V → Bool with r i = true,
        pinned S (graphWeight x y (outside S x y J)) (flip f r a)) *
        (∑ s : V → Bool with s j = true,
          pinned T (graphWeight x y (outside T x y J)) (flip g s b))
      |P * Z - Q| ≤ 64 * δ^2 * Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged
