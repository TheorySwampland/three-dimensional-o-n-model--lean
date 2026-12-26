module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Definition

/-! The one-coordinate mass bound at each intermediate octave in the
weak-field strip argument of response/gap.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail

open Filter
open Stiffness.Slab (fieldKernel)

variable {N : ℕ+}

/-- An octave of longitudinal displacements, tested in the transverse kernel. -/
def Octave (β : ℝ) (i j : Fin N) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 →
    (∑' x, fieldKernel β i j h x) = s → ∀ a : ℕ,
      4 * Annulus.width s ≤ (a : ℝ) → (a : ℝ) ≤ s →
      (∑' x : Site, if 8 * a ≤ (x 0).natAbs ∧ (x 0).natAbs < 16 * a
        then fieldKernel β i j h x else 0) ≤ C * s * (Annulus.width s / (a : ℝ)) ^ 4

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail
end
