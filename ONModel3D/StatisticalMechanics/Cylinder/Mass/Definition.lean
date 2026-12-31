module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Spectrum
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Limit

/-! The second moment at a finite aspect ratio uses the shortest signed
displacements along each axis. Doubling the width keeps the field fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open Filter
open Stiffness.Slab (lift torusKernel fieldStiffness)
open FixedCenter.Large (prismMap)

def moment {N : ℕ+} (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β h : ℝ) (i : Fin 3) :=
  h^2 / 2 * ∑ x : Shape.Box L M,
    (lift x i : ℝ)^2 * torusKernel 0 j β h (prismMap (M * L.val) L.val) x

def Close (N : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (δ : ℝ) : Prop :=
  ∀ᶠ L in Shape.widths, ∀ t ∈ Set.Icc (Excess.upper δ L / 4) (Excess.upper δ L),
    |Shape.magnetic N L β ρ m M t - Shape.magnetic N (2*L) β ρ m M (4*t)| ≤ 1 / (L.val : ℝ) ∧
    ∀ j : Fin N, j ≠ 0 → ∀ i : Fin 3,
      |moment L M j β (Shape.field L ρ m t) i -
        fieldStiffness β 0 j (Shape.field L ρ m t)| ≤ 1 / (L.val : ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
