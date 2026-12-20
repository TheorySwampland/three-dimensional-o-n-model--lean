module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Orthogonal rotations of the finite tensor layers in embedding/polynomial.md,
lines 53–65. This is the finite-dimensional real inner product space version
of PhaseDiagram.Infrared.Generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open scoped InnerProductSpace

structure Generator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : E →L[ℝ] E
  skew : ∀ x y, ⟪op x, y⟫_ℝ = -⟪x, op y⟫_ℝ

namespace Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (B : Generator E)

local instance complete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local instance operatorStar : ContinuousStar (E →L[ℝ] E) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

local instance operatorRat : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

theorem star_op : star B.op = -B.op := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [neg_apply, inner_neg_left, B.skew, neg_neg]

theorem exp_mem_unitary (t : ℝ) :
    NormedSpace.exp (t • B.op) ∈ unitary (E →L[ℝ] E) := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, B.star_op, smul_neg]

def rotation (t : ℝ) : E ≃ₗᵢ[ℝ] E :=
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • B.op), B.exp_mem_unitary t⟩

theorem rotation_apply (t : ℝ) (v : E) :
    B.rotation t v = NormedSpace.exp (t • B.op) v := rfl

theorem rotation_zero_apply (v : E) : B.rotation 0 v = v := by
  rw [rotation_apply, zero_smul ℝ B.op, NormedSpace.exp_zero]
  rfl

theorem rotation_zero : B.rotation 0 = LinearIsometryEquiv.refl ℝ E :=
  LinearIsometryEquiv.ext B.rotation_zero_apply

theorem rotation_add_apply (s t : ℝ) (v : E) :
    B.rotation (s + t) v = B.rotation s (B.rotation t v) := by
  have h : Commute (s • B.op) (t • B.op) := ((Commute.refl B.op).smul_left s).smul_right t
  rw [rotation_apply, add_smul s t B.op, NormedSpace.exp_add_of_commute h]
  rfl

theorem continuous_rotation : Continuous (fun p : ℝ × E => B.rotation p.1 p.2) := by
  have h : Continuous (fun p : ℝ × E => NormedSpace.exp (p.1 • B.op)) :=
    NormedSpace.exp_continuous.comp (continuous_fst.smul continuous_const)
  exact h.clm_apply continuous_snd

theorem hasDerivAt_rotation (t : ℝ) (v : E) :
    HasDerivAt (fun r => B.rotation r v) (B.op (B.rotation t v)) t :=
  (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' B.op t)

theorem op_rotation (t : ℝ) (v : E) : B.op (B.rotation t v) = B.rotation t (B.op v) :=
  DFunLike.congr_fun ((Commute.refl B.op).smul_right t).exp_right.eq v

end Generator
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
