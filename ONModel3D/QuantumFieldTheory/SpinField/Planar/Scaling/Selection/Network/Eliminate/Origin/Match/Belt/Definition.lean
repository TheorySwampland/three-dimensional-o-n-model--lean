module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Annulus

/-! Geometry of the measured blocks and the two observed shells in the finite annulus. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open StatisticalMechanics Stress.Fixed Stress.Fixed.Construction.Mesh.Root

/-- The central tiles excluded from the sparse estimate. -/
def bad (n : ℕ) : Finset Site := box (11 * n + 10)

/-- Interior tiles outside the excluded central box. -/
def good (n : ℕ) : Finset Site := Block.interior n \ bad n

structure Belt (L n s : ℕ) : Prop where
  reference : ∀ v ∈ good n,
    move (Block.center 0 L v) (box (4 * (5 * Block.width L))) ⊆ annulus 256 s
  ball_disjoint : ∀ v ∈ good n,
    Disjoint (Block.ball 0 L v 4) (neighborhood (box (s / 2)))
  ball_subset : ∀ v ∈ good n, Block.ball 0 L v 4 ⊆ annulus 256 s
  inner : Stress.Fixed.shell s ⊆ Block.region 0 L (Block.core n)
  outer_disjoint : Disjoint (Stress.Fixed.shell (256 * s)) (Block.region 0 L (Block.interior n))
  inner_annulus : Stress.Fixed.shell s ⊆ annulus 256 s
  outer_annulus : Stress.Fixed.shell (256 * s) ⊆ annulus 256 s
  interior_neighborhood : neighborhood (Block.region 0 L (Block.interior n)) ⊆ box (4 * 256 * s)
  hole_neighborhood : neighborhood (box (s / 2)) ⊆ box (4 * 256 * s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
