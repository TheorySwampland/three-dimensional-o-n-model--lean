module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Definition

/-! The Riccati estimate in the common field variable and spectral units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (lower upper)

def Normalized (N : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (d : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower d L) (2 * upper d L),
    let u := magnetic N L β ρ m M t / m
    1/2 ≤ u ∧ |u-1| ≤ C * (L.val:ℝ)^(-(1/200):ℝ) ∧
      ∀ j : Fin N, j ≠ 0 → ∀ k : Frequency, fundamental L M k →
        let f := fun x => scaledSpectrum N L β ρ m M x j k
        0 ≤ f t ∧ f t ≤ u/t ∧
          ∃ z, HasDerivAt f z t ∧ |u*z + (f t)^2| ≤ C * (L.val:ℝ)^(-(1/100):ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
end
