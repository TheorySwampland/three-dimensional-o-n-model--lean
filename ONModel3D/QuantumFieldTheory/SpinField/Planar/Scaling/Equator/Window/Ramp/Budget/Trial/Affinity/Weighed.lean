module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints

/-! # Bounds before fixing the two transverse signs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

def Weighed (δ : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {f g : V → V} {i j : V},
    Disjoint S T → Separate S T x y J → 0 ≤ J →
    Orbit S T (graphWeight x y J) δ → Orbit T S (graphWeight x y J) δ →
    Condition S T x y J (δ^2) → Condition T S x y J (δ^2) →
    (∀ k ∈ S, f k ∈ S) → (∀ k ∈ T, g k ∈ T) → i ∈ S → j ∈ T →
    ∀ (a b : V → Circle),
      let W := graphWeight x y J
      let Z := ∫ w, W w ∂XY.product V
      let U := graphWeight x y (outside (S ∪ T) x y J)
      let P := ∑ r, ∑ s, even S T U (orient f a r) (orient g b s)
      let Q := (∑ r, pinned S (graphWeight x y (outside S x y J)) (orient f a r)) *
        (∑ s, pinned T (graphWeight x y (outside T x y J)) (orient g b s))
      let M := ∑ r : V → Bool, ∑ s : V → Bool, sign (r i) * sign (s j) *
        even S T U (orient f a r) (orient g b s)
      (P * Z ≤ Real.exp (10 * δ^2) * Q ∧ Q ≤ Real.exp (10 * δ^2) * (P * Z)) ∧
        |M| ≤ δ^2 * P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
