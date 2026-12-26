module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-! The top coefficient is allowed to vanish. This retains a fixed
degree bound for a whole sequence of shrinking marked windows. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Polynomial

def TopTerm (F : ℝ → ℂ) (n : ℕ) (a : ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.coeff n = a ∧ ∀ t : ℝ, p.eval (t : ℂ) = F t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
