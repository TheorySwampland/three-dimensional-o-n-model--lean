module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith

/-! For a local contraction the defect of isometry is positive, and
its square is dominated by the same defect. Only a single vector is
used in the resulting estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : StarSubalgebra ℝ (E →L[ℝ] E)} {U V : E →L[ℝ] E} {t : ℝ}
    {x y z Ω : E}

def defect (U : E →L[ℝ] E) := 1 - adjoint U * U

theorem defect_mem (h : U ∈ A) : defect U ∈ A :=
  sub_mem (one_mem A) (mul_mem (show adjoint U ∈ A from by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_mem h) h)

theorem defect_apply (U : E →L[ℝ] E) (x : E) :
    defect U x = x - adjoint U (U x) := rfl

theorem defect_form (U : E →L[ℝ] E) (x : E) :
    ⟪x,defect U x⟫_ℝ = ‖x‖^2 - ‖U x‖^2 := by
  rw [defect_apply,inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem defect_sq (hu : ‖U‖ ≤ 1) (x : E) :
    ‖U x‖^2 + ‖defect U x‖^2 ≤ ‖x‖^2 := by
  have hv : ‖adjoint U‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).trans_le hu
  have hh := (adjoint U).le_of_opNorm_le hv (U x)
  rw [one_mul] at hh
  rw [defect_apply,norm_sub_sq_real,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem defect_le (hu : ‖U‖ ≤ 1) (x : E) : ‖defect U x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (defect_sq hu x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
