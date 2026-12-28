module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation

/-!
# Lattice readings of finite words

A letter is a spin component in magnetic units or a bond in units of two
inverse lattice spacings, at the cell of its point. The bond orthogonal to
the mirror is averaged with the bond behind it, so that reflection in the
mirror maps it exactly to minus the bond at the reflected site.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Lattice.Bound (Base base)
open Functional (Letter Word)

/-- One insertion at the origin, at resolution r. -/
def slot (z : Spacing → Spacing) (r : ℕ) : Base → Observable
  | .inl i => base z (Stress.Fixed.Construction.Response.mesh r) (.inl i)
  | .inr i => if i = 0 then (1 / 2 : ℝ) • (base z (Stress.Fixed.Construction.Response.mesh r) (.inr 0) +
      shift (-Pi.single 0 1) (base z (Stress.Fixed.Construction.Response.mesh r) (.inr 0)))
    else base z (Stress.Fixed.Construction.Response.mesh r) (.inr i)

def letter (z : Spacing → Spacing) (r : ℕ) (a : Letter) : Observable :=
  shift (Scaling.Collision.cell (Stress.Fixed.Construction.Response.mesh r) a.2) (slot z r a.1)

/-- The product of all letters of a word. -/
def reading (z : Spacing → Spacing) (r : ℕ) (w : Word) : Observable :=
  (w.map (letter z r)).prod

/-- Vacuum means in the scaling limit along the full sequence of resolutions. -/
def means (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (w : Word) : ℝ :=
  limUnder atTop fun r : ℕ => ∫ σ, reading z r w σ ∂ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
