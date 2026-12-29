module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Each cofactor in dimension three is a signed two-by-two minor.
The three samples at zero and the unit displacements recover its
constant, linear and quadratic contributions to transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

def adjCoeff (M : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![1, (2:ℝ)⁻¹ • ((1+M).adjugate - (1-M).adjugate),
    (2:ℝ)⁻¹ • ((1+M).adjugate + (1-M).adjugate) - 1] d

theorem adjugate_sum (M : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (1 + t • M).adjugate = ∑ d : Fin 3, t ^ d.val • adjCoeff M d := by
  ext i j
  simp only [Fin.sum_univ_three, adjCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, show (0 : Fin 3).val = 0 from rfl,
    show (1 : Fin 3).val = 1 from rfl, show (2 : Fin 3).val = 2 from rfl, pow_zero, pow_one,
    one_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ).adjugate i j
    by rw [Matrix.adjugate_one]]
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
