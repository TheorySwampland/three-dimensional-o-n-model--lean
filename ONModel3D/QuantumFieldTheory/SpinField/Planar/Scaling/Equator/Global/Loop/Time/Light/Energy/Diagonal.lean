module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Flow
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Complex-time evolution in a finite nonnegative spectrum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy

open Complex Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

structure Diagonal (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype F] where
  basis : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ F
  value : F → ℝ
  nonneg : ∀ j, 0 ≤ value j

namespace Diagonal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype F]
  (D : Diagonal E F)

private def multiplier : (F → ℂ) →L[ℂ] (E →L[ℂ] E) := by
  classical
  let rotate := D.basis.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
  exact (rotate.toLinearMap.comp ((toEuclideanCLM (𝕜 := ℂ) (n := F)).toAlgEquiv.toLinearMap.comp
    (diagonalLinearMap F ℂ ℂ))).toContinuousLinearMap

@[no_expose] def run (z : ℂ) : E →L[ℂ] E :=
  multiplier D (fun j => exp (I*z*(D.value j : ℂ)))

theorem coord (z : ℂ) (x : E) (j : F) :
    D.basis (D.run z x) j = exp (I*z*(D.value j : ℂ)) * D.basis x j := by
  classical
  change D.basis (D.basis.symm (toEuclideanCLM (𝕜 := ℂ) (n := F)
    (diagonal fun k => exp (I*z*(D.value k : ℂ))) (D.basis x))) j = _
  rw [D.basis.apply_symm_apply,ofLp_toEuclideanCLM,mulVec_diagonal]

theorem fixed {x : E} (h : ∀ j, D.value j ≠ 0 → D.basis x j = 0) (z : ℂ) : D.run z x = x := by
  apply D.basis.injective
  ext j
  rw [D.coord]
  by_cases hj : D.value j = 0
  · simp [hj]
  · simp [h j hj]

private theorem run_entire : Differentiable ℂ D.run := by
  refine (multiplier D).differentiable.comp (differentiable_pi.mpr fun j => ?_)
  exact Complex.differentiable_exp.comp ((differentiable_id.const_mul I).mul_const (D.value j : ℂ))

private theorem run_zero : D.run 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply D.basis.injective
  ext j
  rw [D.coord]
  simp

private theorem run_add (z w : ℂ) : D.run (z+w) = D.run z * D.run w := by
  apply ContinuousLinearMap.ext
  intro x
  apply D.basis.injective
  ext j
  simp only [mul_apply_eq_comp,D.coord]
  rw [show I*(z+w)*(D.value j : ℂ) = I*z*(D.value j : ℂ) + I*w*(D.value j : ℂ) by ring,
    exp_add,mul_assoc]

variable [CompleteSpace E]

private theorem run_bound {z : ℂ} (hz : 0 ≤ z.im) : ‖D.run z‖ ≤ 1 := by
  classical
  let rotate := (toEuclideanCLM (𝕜 := ℂ) (n := F)).trans D.basis.symm.conjStarAlgEquiv
  change ‖rotate (diagonal fun j => exp (I*z*(D.value j : ℂ)))‖ ≤ 1
  rw [StarAlgEquiv.norm_map rotate,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp]
  have hr : (I*z*(D.value j : ℂ)).re = -(z.im * D.value j) := by simp [Complex.mul_re]
  rw [hr,neg_nonpos]
  exact mul_nonneg hz (D.nonneg j)

private theorem run_star (z : ℂ) : star (D.run z) = D.run (-conj z) := by
  classical
  let rotate := (toEuclideanCLM (𝕜 := ℂ) (n := F)).trans D.basis.symm.conjStarAlgEquiv
  change star (rotate (diagonal fun j => exp (I*z*(D.value j : ℂ)))) =
    rotate (diagonal fun j => exp (I*(-conj z)*(D.value j : ℂ)))
  rw [← map_star,star_eq_conjTranspose,diagonal_conjTranspose]
  congr 2
  funext j
  change conj (exp (I*z*(D.value j : ℂ))) = _
  rw [← exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,mul_neg]

end Diagonal

def flow {ι : Type*} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, Fintype (F i)]
    (D : ∀ i, Diagonal (E i) (F i)) : Ultra.Flow E where
  T i := (D i).run
  entire i := by exact Diagonal.run_entire (D i)
  unit i := by exact Diagonal.run_zero (D i)
  sum i := by exact Diagonal.run_add (D i)
  bound i _ := by exact Diagonal.run_bound (D i)
  adjoint i := by exact Diagonal.run_star (D i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy
end
