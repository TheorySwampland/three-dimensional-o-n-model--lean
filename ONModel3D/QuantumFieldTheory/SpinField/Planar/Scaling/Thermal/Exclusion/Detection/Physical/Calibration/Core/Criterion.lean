module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Unit

/-! A scalar identity checked on product tests suffices for an
operator to be a single contraction on the interior factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion.Detection.Positive (Test prior)
open Positive.Disk (Exterior anchor extension attach attach_inner coupling)
open Positive.Disk.Split (Mask Rim Core Outer Space Ensemble combine Operator actual inside)
open Positive.Rank (Patch)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical InnerProductSpace Topology

variable {h : ℕ} {S : Mask h}

def Interior (S : Mask h) (T : State →L[ℝ] State) : Prop :=
  ∀ U V g k f j, ⟪product S U g f,T (product S V k j)⟫_ℝ =
    (⟪lift g,lift k⟫_ℝ * ⟪base S f,T (base S j)⟫_ℝ) * coupling U V

theorem Interior.actual_operator {T : State →L[ℝ] State} (hi : Interior S T)
    (hh : 1 ≤ h) (ht : ‖T‖ ≤ 1) : ∃ Y : Operator S, actual hh Y = T := by
  let L := (inclusion hh S).toContinuousLinearMap
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact ((inclusion hh S).norm_map _).le
  let B := (adjoint L).comp (T.comp L)
  have hb : ‖B‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
    rw [adjoint.norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) hl).trans ?_
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg T) hl).trans ht)
  let Y : Operator S := ⟨fun _ => B,aestronglyMeasurable_const,fun _ => hb⟩
  have he (f j : Test (Core S)) : ⟪lift f,B (lift j)⟫_ℝ = ⟪base S f,T (base S j)⟫_ℝ := by
    change ⟪lift f,adjoint L (T (L (lift j)))⟫_ℝ = _
    rw [adjoint_inner_right]
    change ⟪inclusion hh S (lift f),T (inclusion hh S (lift j))⟫_ℝ = _
    rw [inclusion_apply,inclusion_apply]
  refine ⟨Y,ext_product hh S fun U V g k f j => ?_⟩
  rw [matrix,hi,inner_lift]
  simp only [Y,he,integral_mul_const]

theorem Interior.limits {T : ℕ → State →L[ℝ] State} {A : State →L[ℝ] State}
    (ht : ∀ n, Interior S (T n))
    (hl : ∀ x y, Tendsto (fun n => ⟪x,T n y⟫_ℝ) atTop (𝓝 ⟪x,A y⟫_ℝ)) :
    Interior S A := by
  intro U V g k f j
  refine tendsto_nhds_unique (hl _ _) ((((hl _ _).const_mul _).mul_const _).congr fun n => ?_)
  exact (ht n U V g k f j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
