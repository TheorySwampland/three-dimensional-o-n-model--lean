module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Row

/-!
# Spin supports of a window and of its velocity channels

The support bounds use the actual lattice-cell integrals. They are
uniform in the phase, orientation and independent heights of the two
grids. All distances in the physical boxes use the supremum norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample}
    {i j k : Label} {x : Site}

/-- Spin sites that can enter a fixed report, including derivatives. -/
def footprint (r : ℕ) (ω : Sample) (j : Label) : Finset Site :=
  (box r).filter fun x => ‖Grid.embed x - N.point ω j‖ ≤ N.length j.1 / 2

/-- A physical box in units of the common clipping width. -/
def region (ω : Sample) (i : Label) (d : ℝ) : Set Site :=
  {x | ‖x - N.anchor ω i‖ ≤ d * N.width}

theorem mem_footprint :
    x ∈ N.footprint r ω j ↔ x ∈ box r ∧ ‖Grid.embed x - N.point ω j‖ ≤ N.length j.1 / 2 :=
  Finset.mem_filter

theorem mem_region {d : ℝ} :
    x ∈ N.region ω i d ↔ ‖Grid.embed x - embed (N.anchor ω i)‖ ≤ d * N.width := by
  change ‖x - N.anchor ω i‖ ≤ d * N.width ↔ _
  rw [← Grid.norm_embed, Grid.embed_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
