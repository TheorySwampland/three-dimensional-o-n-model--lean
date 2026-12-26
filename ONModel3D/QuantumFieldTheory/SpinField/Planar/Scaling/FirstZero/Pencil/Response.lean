module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root.Position

/-! One marked positive leg. Inserting the original positive component
differentiates the radial series. The order of the first zero is used
only at sources whose first parameter is strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch

def response (μ : FieldLaw 2) (A : Source) (f : RealTest) := row (coeff μ A f) 1

def slope (μ : FieldLaw 2) (A : Source) (m : ℕ) (z : ℂ) (f : RealTest) : ℂ :=
  iteratedDeriv m (fun w => w * response μ A f w) z

def multiplicity (μ : FieldLaw 2) (A : Source) : ℕ :=
  order (series μ A) (position μ A)

theorem row_zero (μ : FieldLaw 2) (A : Source) (f : RealTest) :
    row (coeff μ A f) 0 = series μ A := by
  funext w
  simp [row, coeff, word, series, coefficient, sq]

theorem bound_self {μ : FieldLaw 2} {A : Source} {f : RealTest}
    (hm : RegularLaw μ) (ha : Valid A) (hf : Window f) :
    ∃ C : ℝ, 0 ≤ C ∧ Bound (coeff μ A f) C :=
  ⟨_, (norm_nonneg _).trans (le_max_left _ (price μ f (A 1))),
    coeff_bound hm ha hf (le_max_left ..) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
end
