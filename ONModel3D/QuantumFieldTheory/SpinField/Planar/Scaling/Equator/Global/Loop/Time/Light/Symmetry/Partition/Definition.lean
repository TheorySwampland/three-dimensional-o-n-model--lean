module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! Finite partitions of the identity in a von Neumann algebra. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite family of mutually orthogonal projections in the algebra with sum one. -/
structure Partition (T : VonNeumannAlgebra H) where
  I : Type
  finite : Fintype I
  proj : I → H →L[ℂ] H
  mem : ∀ i, proj i ∈ T
  star : ∀ i, IsStarProjection (proj i)
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  sum : ∑ i, proj i = 1

attribute [instance] Partition.finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
