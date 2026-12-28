module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior

/-! Uniformity of the two local estimates before the choice of
old panels, deterministic pins or the public trial positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter Finset StatisticalMechanics MeasureTheory Scale
open NonGaussian (betaChi)
open LayerBridge.Surface (InRegion)
open Trial.Relay (FreeExterior)
open Trial.Substitute (remain)

def Regular (ν : State) (α C : ℝ) (J : ℕ) (U : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {R : ℕ} {c : Site} {S J₀ V P : Finset Site}
    {μ : State} {B X Z : ℝ} {Y₀ Y : Panel} (t : Grid ν R N) (g : Gap c R S),
    t.α = α → t.C = C → t.J = J → t.Prepared U B →
    1/g.width ≤ N^t.β → InRegion betaChi V μ → FreeExterior μ V →
    J₀ ∪ t.W g J₀ ∪ P ⊆ V → Disjoint P (t.W g J₀) →
    0 < X → 0 ≤ Z → 2*Z/X ≤ U * whitePrice ν t.α R t.r →
    Y₀.Fits V Z → Y.Fits (t.W g J₀) Z →
    ∀ q : t.Visit (t.U g J₀),
      q.Projection μ ∧ q.Stability μ X V (remain Y₀ Y q.cut)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
