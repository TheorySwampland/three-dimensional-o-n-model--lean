module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Inside

/-! Exterior, rim and interior test functions form a total family
for the real, unsplit wall plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion.Detection.Positive (Test prior)
open Positive.Disk (Exterior anchor extension attach attach_inner coupling)
open Positive.Disk.Split (Mask Rim Core Outer Space Ensemble combine Operator inside)
open Positive.Rank (Patch)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical InnerProductSpace Topology

variable {h : ℕ} {S : Mask h}

open Positive.Disk.Split (isometry tensor split_combine isometry_apply)
open ContinuousLinearMap (toSpanSingleton)

def product (S : Mask h) (U : Exterior h) (g : Test (Rim S)) (f : Test (Core S)) :=
  attach U (lift (combine S g f))

theorem product_total (hh : 1 ≤ h) (S : Mask h) (u : State)
    (hu : ∀ U g f, ⟪u,product S U g f⟫_ℝ = 0) : u = 0 := by
  refine Positive.Disk.total hh u fun U v => ?_
  let T := ((innerSL ℝ u).comp (attach U)).comp
    (isometry S).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ht (g : Test (Rim S)) (f : Test (Core S)) :
      T (tensor S (lift f) (lift g)) = 0 := by
    rw [← split_combine,← isometry_apply]
    change ⟪u,attach U ((isometry S).symm ((isometry S) _))⟫_ℝ = 0
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hu _ _ _
  have hy (x : Space S) (y : Positive.Plane (Rim S)) : T (tensor S x y) = 0 := by
    refine Positive.dense.induction_on (p := fun v => T (tensor S x v) = 0) y
      (isClosed_eq (by fun_prop) continuous_const) fun g => ?_
    exact Positive.dense.induction_on (p := fun w => T (tensor S w (lift g)) = 0) x
      (isClosed_eq (by fun_prop) continuous_const) (ht g)
  have he (w : Ensemble S) : T w = 0 := by
    refine Lp.induction (by norm_num) (fun w : Ensemble S => T w = 0) ?_ ?_
      (isClosed_eq T.continuous continuous_const) w
    · intro c t h₁ h₂
      rw [Lp.simpleFunc.coe_indicatorConst,indicatorConstLp_eq_toSpanSingleton_compLp]
      exact hy c _
    intro f g _ _ _ hf hg
    rw [map_add,hf,hg,zero_add]
  have hw := he (isometry S v)
  change ⟪u,attach U ((isometry S).symm ((isometry S) v))⟫_ℝ = 0 at hw
  rwa [LinearIsometryEquiv.symm_apply_apply] at hw

theorem ext_product (hh : 1 ≤ h) (S : Mask h) {A B : State →L[ℝ] State}
    (ht : ∀ U V g k f j, ⟪product S U g f,A (product S V k j)⟫_ℝ =
      ⟪product S U g f,B (product S V k j)⟫_ℝ) : A = B := by
  have he (V k j) : A (product S V k j) = B (product S V k j) := by
    refine sub_eq_zero.mp (product_total hh S _ fun U g f => ?_)
    rw [real_inner_comm,inner_sub_right,ht,sub_self]
  have ha : adjoint A = adjoint B := by
    refine ContinuousLinearMap.ext fun x => sub_eq_zero.mp (product_total hh S _ fun V k j => ?_)
    rw [inner_sub_left,adjoint_inner_left,adjoint_inner_left,he,sub_self]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using congrArg adjoint ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
