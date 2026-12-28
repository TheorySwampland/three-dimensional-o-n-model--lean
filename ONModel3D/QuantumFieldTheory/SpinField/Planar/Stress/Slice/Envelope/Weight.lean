module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion

/-! # Ordered bounds for a magnetic word with two prescribed endpoints -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

variable (p : ℝ) (v x : Point 2) {n : ℕ} (y : Config 2 n) (i : Fin n)

/-- A magnetic vertex is charged for either endpoint or a later vertex.
The exponent is the same for all three types of edges. -/
def twoVertex : ℝ :=
  1 + ‖y i - (x + v)‖ ^ (-p) + ‖y i - (x - v)‖ ^ (-p) +
    ∑ j ∈ Finset.univ.filter (i < ·), ‖y i - y j‖ ^ (-p)

theorem twoVertex_one_le : 1 ≤ twoVertex p v x y i := by
  unfold twoVertex
  repeat' apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_rfl

theorem twoVertex_nonneg : 0 ≤ twoVertex p v x y i :=
  zero_le_one.trans (twoVertex_one_le p v x y i)

theorem twoVertex_add_le : ‖y i - (x + v)‖ ^ (-p) ≤ twoVertex p v x y i := by
  unfold twoVertex
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_left zero_le_one

theorem twoVertex_sub_le : ‖y i - (x - v)‖ ^ (-p) ≤ twoVertex p v x y i := by
  unfold twoVertex
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_left (by positivity)

theorem twoVertex_pair_le (j : Fin n) (hij : i < j) :
    ‖y i - y j‖ ^ (-p) ≤ twoVertex p v x y i := by
  unfold twoVertex
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact Finset.single_le_sum (f := fun k => ‖y i - y k‖ ^ (-p))
    (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
