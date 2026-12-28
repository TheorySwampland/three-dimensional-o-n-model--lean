module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Gaussian

/-! Local replacement before spending its budget. The error associated
to a level may depend on the panel height, independently of the draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Finset StatisticalMechanics Scale UniqueCFT.Entropy
open Trial.Magnetic (old localH)

/-- Keep only older Gaussian readings outside the new trial region. -/
def mask (Y : Panel) (W : Finset Site) : Panel := ⟨Y.support \ W, Y.weight⟩

namespace Grid

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

def Inductive (U W : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (B : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ e : ℕ → ℝ,
    (∀ i < t.f, 0 ≤ e i) ∧
    (∀ ω : t.Ω U, ∀ i < t.f, t.Local ω i (t.good ω i)
      (localH μ X V) (old (truth P)) (old (D ∪ (t.panel W s).read)) (e i)) ∧
    ∀ i < t.f, e i ≤ B / N^4 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
      (1 + cmi (Shell.H μ X V) (truth P) D (truth W))

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
