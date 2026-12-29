module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Row

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast

open MeasureTheory Finset UniqueCFT.Entropy Assembly Project
open Scaling.Equator.Prior.Square (shannon)

/-- The actual finite sets touched by each resampling matrix. -/
structure Cut {α : Type} [DecidableEq α] (ι : Type) (D : Finset α) where
  Y : ι → Finset α
  Z : ι → Finset α
  hy : ∀ i, Y i ⊆ D
  hz : ∀ i, Z i ⊆ D
  hd : ∀ i, Disjoint (Y i) (Z i)
  hp : ∀ i j, i ≠ j → Disjoint (Y i ∪ Z i) (Y j ∪ Z j)

namespace Cut

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {D : Finset α}
    (c : Cut ι D) (μ : ProbabilityMeasure (α → Bool))

def projection (S : Finset ι) := T D (S.biUnion c.Y) (amplitude μ c.hy c.hz S)

omit [DecidableEq ι] in
theorem projection_empty : c.projection μ ∅ = 1 := by
  rw [projection,biUnion_empty]
  exact matrix_empty D

theorem projection_insert {i : ι} {S : Finset ι} (hi : i ∉ S) :
    c.projection μ (insert i S) = T D (c.Y i) (single μ (c.hy i) (c.hz i)) * c.projection μ S :=
  advance μ c.hy c.hz c.hp hi

theorem projection_norm (S : Finset ι) : ‖c.projection μ S‖ ≤ 1 :=
  T_norm_le_one (normalized μ c.hy c.hz c.hd c.hp S)

omit [DecidableEq ι] in
theorem single_norm (i : ι) : ‖T D (c.Y i) (single μ (c.hy i) (c.hz i))‖ ≤ 1 :=
  T_norm_le_one (single_normal μ (c.hy i) (c.hz i) (c.hd i))

def price (S : Finset ι) : ℝ :=
  ∑ i ∈ S, cmi (shannon μ) (c.Y i) (c.Z i) (D \ (c.Y i ∪ c.Z i))

theorem charge (S : Finset ι) :
    Variance.entropy (joint μ (fit S c.hy)) (proposal μ c.hy c.hz S) ≤ c.price μ S :=
  entropy_bound μ c.hy c.hz c.hd c.hp S

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast
end
