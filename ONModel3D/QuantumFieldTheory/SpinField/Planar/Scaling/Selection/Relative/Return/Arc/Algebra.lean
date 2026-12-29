module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Arc.Algebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A finite linear system with coefficients obeying the common Euler
rule has the same rule on each component of its solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated.Arc

open MvPowerSeries

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {R : Type*} [CommRing R] [Algebra ℝ R]
    {F : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {D : ι → Derivation ℝ R R} {p : R →ₐ[ℝ] Quotient F M}

/-- The nonsingular inverse has the Euler rule entry by entry. -/
theorem matrix_inv (A : Matrix κ κ R) (hA : ∀ i j, Rule D p (A i j))
    (hdet : IsUnit A.det) (i j : κ) : Rule D p (A⁻¹ i j) := by
  let B : Matrix κ κ (algebra D p) := fun i j => ⟨A i j,hA i j⟩
  let f := (algebra D p).val
  have he : f.mapMatrix B = A := rfl
  have hd : f B.det = A.det := (f.map_det B).trans (congrArg Matrix.det he)
  have hAdj : f.mapMatrix B.adjugate = A.adjugate := (f.map_adjugate B).trans (congrArg Matrix.adjugate he)
  have h₁ : Rule D p ((hdet.unit : R)) := by
    rw [hdet.unit_spec,← hd]
    exact B.det.property
  have h₂ : Rule D p (A.adjugate i j) := by
    rw [← hAdj]
    exact (B.adjugate i j).property
  rw [Matrix.nonsing_inv_apply A hdet,Matrix.smul_apply,smul_eq_mul]
  exact (algebra D p).mul_mem (unit_inv D p hdet.unit h₁) h₂

/-- Every solution of an invertible system with a compatible right
hand side obeys the Euler rule. -/
theorem solve (A : Matrix κ κ R) (hA : ∀ i j, Rule D p (A i j))
    (hdet : IsUnit A.det) {x y : κ → R} (hy : ∀ i, Rule D p (y i)) (hxy : A.mulVec x = y)
    (i : κ) : Rule D p (x i) := by
  have hx : (A⁻¹).mulVec y = x := by
    rw [← hxy,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hdet,Matrix.one_mulVec]
  rw [← hx,Matrix.mulVec, dotProduct]
  exact rule_sum D p _ _ fun j _ => (algebra D p).mul_mem (matrix_inv A hA hdet i j) (hy j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated.Arc
end
