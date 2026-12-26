module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Limit

/-! The moment scale of response/annulus.md (1) for an infinite
transverse kernel of prescribed mass in a positive field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Filter
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)

variable {N : ℕ+}

def width (s : ℝ) : ℝ := s / Real.sqrt (Real.log s)

def Input (β : ℝ) (i j : Fin N) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 →
    (∑' x, fieldKernel β i j h x) = s →
    (∑' x : Site, (rad x : ℝ) ^ k * fieldKernel β i j h x) ≤ C * s * (width s) ^ k

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
end
