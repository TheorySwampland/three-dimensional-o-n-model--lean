module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Peak

/-! The uniform part of the spectral estimates on the common field window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open Excess (lower upper)

def Rough (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
    ∀ (i : Fin N) (k : Frequency), fundamental L r k →
      |scaledSpectrum N L β ρ m r t i k| ≤ C * upper δ L / height k ^ 2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
