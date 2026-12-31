module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Power

/-! The transverse comparison on the full field interval retains
the factor t² and a fixed fourth power of the mode height. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter
open Excess (lower upper)

def Weighted (N : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (d : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ L in Shape.widths, ∀ t ∈ Set.Icc (lower d L) (upper d L),
    ∀ j : Fin N, j ≠ 0 → ∀ k : Shape.Frequency, Shape.fundamental L M k →
      |t^2 * (Shape.scaledSpectrum N L β ρ m M t j k - Shape.target M t j k)| ≤
        C * Shape.height k ^ 4 * (L.val:ℝ)^(-d/2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
