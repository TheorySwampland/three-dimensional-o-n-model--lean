module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Haar
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A real skew-adjoint generator gives an orthogonal one-parameter
family acting on the internal spin space. Its derivative supplies the
infinitesimal variation at each spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open scoped InnerProductSpace

structure Generator (N : ℕ+) where
  op : SpinSpace N →L[ℝ] SpinSpace N
  skew : ∀ x y, ⟪op x,y⟫_ℝ = -⟪x,op y⟫_ℝ

namespace Generator

variable {N : ℕ+} (B : Generator N)

local instance spinRat (N : ℕ+) : NormedAlgebra ℚ (SpinSpace N →L[ℝ] SpinSpace N) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

theorem star_op : star B.op = -B.op := by
  rw [ContinuousLinearMap.star_eq_adjoint,eq_comm,ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [neg_apply,inner_neg_left,B.skew,neg_neg]

theorem exp_mem_unitary (t : ℝ) :
    NormedSpace.exp (t • B.op) ∈ unitary (SpinSpace N →L[ℝ] SpinSpace N) := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,star_smul,star_trivial,B.star_op,smul_neg]

def rotation (t : ℝ) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • B.op),B.exp_mem_unitary t⟩

theorem rotation_apply (t : ℝ) (v : SpinSpace N) :
    B.rotation t v = NormedSpace.exp (t • B.op) v := rfl

theorem rotation_zero_apply (v : SpinSpace N) : B.rotation 0 v = v := by
  rw [rotation_apply,zero_smul ℝ B.op,NormedSpace.exp_zero]
  rfl

theorem rotation_zero : B.rotation 0 = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext B.rotation_zero_apply

theorem rotation_add_apply (s t : ℝ) (v : SpinSpace N) :
    B.rotation (s+t) v = B.rotation s (B.rotation t v) := by
  have h : Commute (s • B.op) (t • B.op) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp,smul_apply,map_smul]
    exact smul_comm t s (B.op (B.op x))
  rw [rotation_apply,add_smul s t B.op,NormedSpace.exp_add_of_commute h]
  rfl

theorem continuous_rotation : Continuous (fun p : ℝ × SpinSpace N => B.rotation p.1 p.2) := by
  have h : Continuous (fun p : ℝ × SpinSpace N => NormedSpace.exp (p.1 • B.op)) :=
    NormedSpace.exp_continuous.comp (continuous_fst.smul continuous_const)
  exact h.clm_apply continuous_snd

theorem hasDerivAt_rotation (t : ℝ) (v : SpinSpace N) :
    HasDerivAt (fun r => B.rotation r v) (B.op (B.rotation t v)) t :=
  (ContinuousLinearMap.apply ℝ (SpinSpace N) v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' B.op t)

end Generator
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
