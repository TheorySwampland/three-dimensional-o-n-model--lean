module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints

/-! The cost of restoring active signs is paid separately on each end
of the graph. Thus a finite family only needs a sum of absolute values
for each sign assignment. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist

def Bound : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T K L K' L' : Finset V} {x y : E → V} {J : E → ℝ} {δ : ℝ}
    {f g h k : V → V} {F G : Test V},
    Disjoint S T → Affinity.Separate S T x y J → 0 ≤ J →
    S.Nonempty → T.Nonempty → 0 ≤ δ → δ ≤ 1 →
    (∀ a b : V → Circle, ∀ z : Circle,
      Affinity.even S T (graphWeight x y J) a (fun i => z * b i) ≤
        Real.exp δ * Affinity.even S T (graphWeight x y J) a b) →
    (∀ i ∈ S, f i ∈ S) → (∀ i ∈ S, g i ∈ S) →
    (∀ i ∈ T, h i ∈ T) → (∀ i ∈ T, k i ∈ T) →
    Reads K L F → Symmetric F → Reads K' L' G → Symmetric G →
    ∀ a b : V → Circle,
    |pair S T x y J a b f g h k F G * (∫ z, graphWeight x y J z ∂XY.product V) -
      single S x y J a f g F * single T x y J b h k G| ≤
    (11 * Real.exp 11 * δ) * ((4:ℝ)^(K.card+L.card+1) * mean F * Pin.mass S x y J a f g) *
      ((4:ℝ)^(K'.card+L'.card+1) * mean G * Pin.mass T x y J b h k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
