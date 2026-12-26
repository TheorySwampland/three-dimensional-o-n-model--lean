module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Level

/-! Section levels and their pressure normalization in density-energy.md and tile.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure

open MeasureTheory Filter PhaseDiagram
open FixedCenter.Large (prismMap target twist uniform action)
open FixedCenter.Large.Charge (plane layerKernel level cycle sectionLevel)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M n : ℕ}

/-- The logarithm of the transfer level per site of the section.
The field and tilt have not been subtracted. -/
def sectionLog (β : ℝ) (hij : i ≠ j) (h t : ℝ) (M : ℕ) [NeZero M] : ℝ :=
  Real.log (level β (fun _ : Plate M => (plane hij).turn) (fun _ => t)
    (fieldPotential β i h M)) / (M:ℝ)^2

def bulk (β : ℝ) (hij : i ≠ j) (h t : ℝ) : ℝ :=
  limUnder atTop (fun m : ℕ => sectionLog β hij h t (m+1))

def gain (β : ℝ) (hij : i ≠ j) (h t : ℝ) : ℝ :=
  bulk β hij h t - bulk β hij h 0

def dual (g : ℝ → ℝ) (v : ℝ) := sSup (Set.range fun t => t * v - g t)

/-- Scalar facts for the untwisted reference pressure. -/
structure Shape (B : ℝ) (g : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  even : ∀ t, g (-t) = g t
  convex : ConvexOn ℝ Set.univ g
  small : ∀ t : ℝ, |t| ≤ 1 → g t ≤ B * t^2
  nonneg : ∀ t, 0 ≤ g t

/-- Cutting the transverse section into single sites allows arbitrary slopes. -/
def Linear (g : ℝ → ℝ) (b C : ℝ) : Prop := ∀ t, b * |t| - C ≤ g t

/-- The dyadic form of the chessboard lower bound. The block of side
four times its active radius leaves room for an odd central cube. -/
def Tile (g : ℝ → ℝ) (C : ℝ) : Prop := ∀ t : ℝ, ∀ k : ℕ,
  |t| * (2:ℝ)^k - C * (1 + Real.log ((2:ℝ)^k)) ≤ (4 * (2:ℝ)^k)^3 * g t

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure
end
