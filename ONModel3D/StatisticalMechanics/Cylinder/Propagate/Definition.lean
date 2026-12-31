module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Power
public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Definition

/-! The high-field comparison uses just the second moment of the bulk
kernel. The other input is a differential estimate at the finite width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (lower upper)
open Stiffness.Slab (fieldStiffness)
open scoped Topology

def Expansion (N : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (d : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ L in widths,
    ∀ t ∈ Set.Icc (upper d L / 4) (upper d L), ∀ j : Fin N, j ≠ 0 → ∀ k : Frequency,
      |t^2 * (scaledSpectrum N L β ρ m M t j 0 - scaledSpectrum N L β ρ m M t j k) -
        wave M k / ρ * fieldStiffness β 0 j (Shape.field L ρ m t)| ≤
          C * height k ^ 4 * (L.val:ℝ)^(-d/2)

def Magnetization (N : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (d : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower d L) (2 * upper d L),
    |magnetic N L β ρ m M t - m| ≤ C * (L.val:ℝ)^(-(1/200):ℝ)

def BulkLimit (N : ℕ+) (β ρ : ℝ) : Prop :=
  ∀ j : Fin N, j ≠ 0 → Tendsto (fieldStiffness β 0 j) (𝓝[>] 0) (𝓝 ρ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
end
