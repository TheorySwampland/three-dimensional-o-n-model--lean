module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Diagram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Record

/-! The comparison for two angular records on a finite graph.
Each endpoint has an independent axis for its recorded spin flips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist MeasureTheory
open Stress.Fixed.Gap.Arm.Uncolored
open Stress.Fixed.Construction.WallGate


def Bound (δ : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T I O : Finset V} {x y : E → V} {J : E → ℝ} {f g : V → V} {i j : V}
    {U R : (V → Circle) → ℝ} {F : (V → Circle) → (V → Circle) → ℝ},
    Disjoint S T → Separate S T x y J → 0 ≤ J →
    Boundary S x y J I → Boundary T x y J O →
    Orbit S T (graphWeight x y J) δ → Orbit T S (graphWeight x y J) δ →
    Condition S T x y J (δ^2) → Condition T S x y J (δ^2) →
    IsRecord S I x y J f U → IsRecord T O x y J g R →
    i ∈ S → j ∈ T → Continuous F.uncurry → (∀ a b, 0 ≤ F a b) →
    (∀ a b (r : V → Bool), r i = true → F (flip f r a) b = F a b) →
    (∀ a b (r : V → Bool), r j = true → F a (flip g r b) = F a b) →
    ∀ z : Circle,
      let W := graphWeight x y J
      let Z := ∫ w, W w ∂XY.product V
      let P := ∫ a, ∫ b, U a * R b * F a b * Affinity.even S T W a (Affinity.spin z b) ∂XY.product V ∂XY.product V
      let Q := ∫ a, ∫ b, U a * R b * F a b * (pinned S W a * pinned T W b) ∂XY.product V ∂XY.product V
      |P * Z - Q| ≤ 64 * δ^2 * Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
end
