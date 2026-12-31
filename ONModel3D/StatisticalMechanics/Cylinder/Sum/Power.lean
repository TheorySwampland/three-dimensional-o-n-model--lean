module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Signal

/-! Spectral variance of a real linear statistic with a finite set of
time frequencies. Both orientations of each spatial pair are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Mehler (Label)
open Reading (Full)

variable {N : ℕ+} {S : Finset Label}

def power (β ρ m A δ : ℝ) (r M : ℕ) [NeZero M] (c : Full N S) (L : ℕ+) (B : Finset ℤ) : ℝ :=
  ∑ i, ∑ v : Slot S, ∑ j ∈ B, ‖symbol m A r M c i v j‖ ^ 2 / (M:ℝ) * (m^2/ρ) *
    Sum.spectral N L β ρ m M δ i (spatial v) j

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
