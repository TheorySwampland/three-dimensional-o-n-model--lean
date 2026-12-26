module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge

/-! Planar reflection across a gap controls the translation of a whole
group, including coincident labels of the same sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter MeasureTheory QFTInfra.Foundation NonGaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def sites (ν : State) (t : ℝ) {k : ℕ} (u v : Fin k → Site) : ℝ :=
  t ^ (k+k) * (siteMoment ν (List.ofFn u) (List.ofFn v)).re

def Travel (ν : State) (z : UnitFn) : Prop :=
  ∀ (k : ℕ) (x y : Point 2), x ≠ y → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ᶠ a in (atBot : Filter Spacing), ∀ (u v : Fin k → Site),
      (∀ i, dist (latticePoint a.val (u i)) x ≤ δ) →
      (∀ i, dist (latticePoint a.val (v i)) y ≤ δ) →
      ∀ w : Site, ‖latticePoint a.val w‖ ≤ δ →
        |sites ν (z a).val (fun i => w + u i) v - sites ν (z a).val u v| ≤
          C * ‖latticePoint a.val w‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
end
