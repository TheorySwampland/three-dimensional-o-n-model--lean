module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Peak

/-! The field derivative of the finite spectrum, in physical field units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open Filter Shape
open Excess (lower upper)

/-- The derivative with respect to the scaled variable is the physical slope
times the conversion factor. The estimate includes the centered zero mode. -/
def Riccati (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
    ∀ (i : Fin N) (k : Frequency), fundamental L r k →
      ∃ d : ℝ, HasDerivAt (fun u => spectrum N L β ρ m r u i k) (scaleField L ρ m * d) t ∧
        |magnetic N L β ρ m r t * d + spectrum N L β ρ m r t i k ^ 2| ≤
          C * (L.val : ℝ) ^ (4 - 1/100 : ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
