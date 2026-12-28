module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

/-! The local statement needed for simultaneously moving shells.
Only the normalized precision and the tail of the old conditional
information enter the hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter MeasureTheory Finset StatisticalMechanics Scale
open NonGaussian (betaChi boxSum)
open LayerBridge.Surface (InRegion)
open scoped Real

variable {α : ℝ} {J : ℕ}

def Reserve.shell (a : Reserve α J) (ν : State) (C U κ : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {J₀ P S Λ V : Finset Site}
    (t : Grid ν R N) (G : Gap c R S) (σ : SpinConfiguration 2)
    (X Z : ℝ) (Y₀ Y : Panel),
    let μ := volumeLaw betaChi Λ 0 σ
    let W := t.W G J₀
    t.Matches a C i → 1/G.width ≤ N^t.β → N^4 ≤ R →
    InRegion betaChi V μ → V ⊆ Λ → J₀ ∪ W ∪ P ⊆ V → Disjoint P W →
    Disjoint Y₀.support W → Y₀.Fits V Z → Y.Fits W Z →
    0 < X → X ≤ boxSum ν R → 0 ≤ Z → Z/X ≤ U * (precision t.α ν R t.r / boxSum ν R) →
    (∀ e : Set White.Sample,
      (∫ q in e, max (Centered.increment μ X V J₀ P W Y₀ q) 0 ∂White.law μ X) ≤
        N^10 * √((White.law μ X).real e)) →
      t.Replaced (t.U G J₀) μ X V P (truth J₀ ∪ Y₀.read) Y W κ


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
