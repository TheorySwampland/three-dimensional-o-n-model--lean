module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Split

/-! # The comparison against one uniform-direction pin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

def Condition (S T : Finset V) (x y : E → V) (J : E → ℝ) (L : ℝ) : Prop :=
  ∀ {q : V → V}, (∀ i ∈ S, q i ∈ S) → ∀ (a : V → Circle) (z : Circle),
    let W := graphWeight x y J
    let U := graphWeight x y (outside S x y J)
    let P := (∑ r, even S T U (orient q a r) (fun _ => z)) * ∫ w, W w ∂XY.product V
    let Q := (∑ r, pinned S U (orient q a r)) * pinned T W 1
    P ≤ Real.exp (3*L) * Q ∧ Q ≤ Real.exp (3*L) * P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
