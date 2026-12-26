module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Quadratic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The negative square sum over unordered pairs commutes with all
orthogonal transformations. Schur's lemma applies on every irreducible
complex carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

namespace Regular

variable (h : Regular R)

def operator : Module.End ℂ (Carrier d) :=
  -(∑ i, ∑ j ∈ Ioi i, h.generator i j * h.generator i j)

theorem operator_apply (v : Carrier d) :
    h.operator v = -(∑ i, ∑ j ∈ Ioi i, h.generator i j (h.generator i j v)) := by
  simp only [operator, LinearMap.neg_apply, LinearMap.sum_apply, mul_apply_eq_comp]

theorem conjugate_square (g : GroupO N) (A : Module.End ℂ (Carrier d)) :
    R g⁻¹ * A * R g * (R g⁻¹ * A * R g) = R g⁻¹ * (A * A) * R g := by
  have hu : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (R g⁻¹ * A) (R g), hu, mul_one, mul_assoc (R g⁻¹) A A]

theorem invariant (g : GroupO N) : R g⁻¹ * h.operator * R g = h.operator := by
  have he := h.quadratic_invariant g
  simp only [conjugate_square, ← sum_mul, ← mul_sum] at he
  rw [ordered_square, mul_add, add_mul] at he
  unfold operator
  rw [mul_neg, neg_mul]
  apply congrArg Neg.neg
  apply (smul_right_inj (two_ne_zero : (2:ℂ) ≠ 0)).mp
  rw [two_smul, two_smul]
  exact he

theorem commute (g : GroupO N) : h.operator * R g = R g * h.operator := by
  have he := congrArg (fun A => R g * A) (h.invariant g)
  rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at he
  exact he

def intertwiner : R.IntertwiningMap R := ⟨h.operator, h.commute⟩

theorem scalar (hir : R.IsIrreducible) :
    ∃ z : ℂ, ∀ v, h.operator v = z • v := by
  let _ := hir
  obtain ⟨z, hz⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 h.intertwiner
  refine ⟨z, fun v => ?_⟩
  exact congrArg (fun F : R.IntertwiningMap R => F v) hz.symm

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
