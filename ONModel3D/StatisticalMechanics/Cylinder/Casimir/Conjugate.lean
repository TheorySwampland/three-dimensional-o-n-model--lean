module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Generator

/-! Conjugating a coordinate rotation mixes the two coordinate
indices independently by the original orthogonal matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem inverse_val (g : GroupO N) : (g⁻¹).val = g.valᵀ := rfl

theorem conjugate_single (g : GroupO N) (i j k l : Fin N) :
    ((g⁻¹).val * (Matrix.single i j 1 : Mat N) * g.val) k l = g.val i k * g.val j l := by
  rw [inverse_val, Matrix.mul_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]

theorem gen_entry (a b k l : Fin N) :
    gen a b k l = (if b = k then if a = l then 1 else 0 else 0) -
      (if b = l then if a = k then 1 else 0 else 0) := by
  simp only [gen, Matrix.sub_apply, Matrix.single_apply, ite_and]
  split_ifs <;> rfl

theorem conjugate_gen (g : GroupO N) (i j : Fin N) :
    (g⁻¹).val * gen i j * g.val = ∑ a, g.val i a • ∑ b, g.val j b • gen a b := by
  ext k l
  rw [gen, mul_sub, sub_mul, Matrix.sub_apply,
    conjugate_single, conjugate_single]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gen_entry, mul_sub, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

theorem conjugate_deriv (g : GroupO N) (h : i ≠ j) :
    HasDerivAt (fun t => (g⁻¹ * rot h t * g).val) ((g⁻¹).val * gen i j * g.val) 0 := by
  let L := (LinearMap.mulLeft ℝ (g⁻¹).val).toContinuousLinearMap
  let M := (LinearMap.mulRight ℝ g.val).toContinuousLinearMap
  exact M.hasFDerivAt.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 (plane_deriv h))

namespace Regular

variable (h : Regular R)

theorem conjugate (g : GroupO N) (i j : Fin N) (v : Carrier d) :
    R g⁻¹ (h.generator i j (R g v)) = h.differential v ((g⁻¹).val * gen i j * g.val) := by
  by_cases hij : i = j
  · subst j; simp [generator_self, gen_self]
  let L := (R g⁻¹).toContinuousLinearMap.restrictScalars ℝ
  have hh := L.hasFDerivAt.comp_hasDerivAt 0 (h.orbit hij (R g v))
  have he := h.path v (r := fun t => g⁻¹ * rot hij t * g)
    (by rw [rot_zero, mul_one, inv_mul_cancel]) (conjugate_deriv g hij)
  refine hh.unique (he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change R g⁻¹ (R (rot hij t) (R g v)) = R (g⁻¹ * rot hij t * g) v
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]

theorem transform (g : GroupO N) (i j : Fin N) :
    R g⁻¹ * h.generator i j * R g =
      ∑ a, g.val i a • ∑ b, g.val j b • h.generator a b := by
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, conjugate h, conjugate_gen]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, generator_apply]

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
