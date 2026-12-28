module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Scalar

/-! The combined cost for one unsigned record and a two-color
insertion. Both terms use the same unnormalized marginals. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

def Control : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {f g h k : V → V} {i j i' j' : V},
    Disjoint S T → Separate S T x y J → 0 ≤ J → 0 ≤ L →
    Rotates S T (graphWeight x y J) L → S.Nonempty → T.Nonempty →
    (∀ i ∈ S, f i ∈ S) → (∀ i ∈ S, g i ∈ S) →
    (∀ i ∈ T, h i ∈ T) → (∀ i ∈ T, k i ∈ T) →
    i ∈ S → j ∈ S → i' ∈ T → j' ∈ T → ∀ a b : V → Circle,
    |total S T x y J a b f g h k * (∫ z, graphWeight x y J z ∂XY.product V) -
      mass S x y J a f g * mass T x y J b h k| +
      |word S T x y J a b f g h k i j i' j'| * (∫ z, graphWeight x y J z ∂XY.product V) ≤
      (Real.exp (11*L) - 1) * (mass S x y J a f g * mass T x y J b h k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
