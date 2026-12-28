module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Gram

/-! Adjoin a continuous exterior state to an arbitrary square wave.
The norm estimate follows from the lattice scalar product on pairs
of continuous patch functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Cross.Plane (State)

def join (U : Exterior h) : Test (Patch h) →ₗ[ℝ] State where
  toFun f := project0 (vector U f)
  map_add' f g := by
    rw [← map_add]
    refine congrArg project0 (ContinuousMap.ext fun σ => ?_)
    rw [ContinuousMap.add_apply,vector_apply,vector_apply,vector_apply]
    simp only [product,ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.add_apply]
    ring
  map_smul' c f := by
    change project0 (vector U (c • f)) = c • project0 (vector U f)
    rw [← map_smul]
    refine congrArg project0 (ContinuousMap.ext fun σ => ?_)
    rw [ContinuousMap.smul_apply,vector_apply,vector_apply]
    simp only [product,ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.smul_apply,
      smul_eq_mul]
    ring

theorem join_bound (hh : 1 ≤ h) (U : Exterior h) (f : Test (Patch h)) :
    ‖join U f‖ ≤ Real.sqrt |coupling U U| * ‖lift f‖ := by
  have he : ‖join U f‖^2 = ‖lift f‖^2 * coupling U U := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact products hh U U f f
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,Real.sq_sqrt (abs_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)

def attach (U : Exterior h) : Square.Space h →L[ℝ] State :=
  (join U).extendOfNorm lift.toLinearMap

theorem attach_lift (hh : 1 ≤ h) (U : Exterior h) (f : Test (Patch h)) :
    attach U (lift f) = project0 (vector U f) :=
  LinearMap.extendOfNorm_eq dense ⟨_,join_bound hh U⟩ f

theorem attach_inner (hh : 1 ≤ h) (U V : Exterior h) (x y : Square.Space h) :
    ⟪attach U x,attach V y⟫_ℝ = ⟪x,y⟫_ℝ * coupling U V := by
  refine dense.induction_on (p := fun u =>
    ⟪attach U u,attach V y⟫_ℝ = ⟪u,y⟫_ℝ * coupling U V) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  refine dense.induction_on (p := fun u =>
    ⟪attach U (lift f),attach V u⟫_ℝ = ⟪lift f,u⟫_ℝ * coupling U V) y
      (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  rw [attach_lift hh,attach_lift hh,products hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
