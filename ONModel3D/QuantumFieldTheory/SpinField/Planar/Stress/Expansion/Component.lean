module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion
import Mathlib.Data.Matrix.Basis

/-! # The unique cubic component of a symmetric matrix unit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical MeasureTheory QFTInfra.Foundation

def partOf (t : Fin 3 × Fin 3) : Part := if t.1 = t.2 then .diagonal else .shear

theorem component_wrong {p : Part} (t : Fin 3 × Fin 3) (h : p ≠ partOf t) (A : Tensor) :
    component A p t.1 t.2 = 0 := by
  by_cases hh : t.1 = t.2
  · cases p <;> simp_all [partOf, component]
  · cases p <;> simp_all [partOf, component]

theorem component_pair (t : Fin 3 × Fin 3) :
    component (Insertion.pair t) (partOf t) = Insertion.pair t := by
  rcases t with ⟨i, j⟩
  by_cases h : i = j
  · subst j
    simp [partOf, component, Insertion.pair, Matrix.diag_add, Matrix.diag_single_same]
    rw [← Matrix.diagonal_single, Matrix.diagonal_add]
    rfl
  · simp [partOf, h, component, Insertion.pair, Matrix.diag_add,
      Matrix.diag_single_of_ne _ _ _ (Ne.symm h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
