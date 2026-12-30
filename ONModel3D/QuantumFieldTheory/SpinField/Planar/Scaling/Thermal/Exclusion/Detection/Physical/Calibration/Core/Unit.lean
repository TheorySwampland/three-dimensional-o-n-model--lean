module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clamp

/-! Read the interior factor using the normalized exterior vector
and the constant rim function. Its matrix coefficients determine
every constant family of interior operators. -/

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

open Positive.Disk (intertwines anchor_norm)
open Positive.Disk.Split (split split_inside split_lift_ae slice_combine)

theorem combine_ae (g : Test (Rim S)) (f : Test (Core S)) :
    ⇑(split S (lift (combine S g f))) =ᵐ[prior (Rim S)] fun z => g z • lift f := by
  filter_upwards [split_lift_ae S (combine S g f)] with z hz
  rw [hz,slice_combine,map_smul]

theorem matrix (hh : 1 ≤ h) (Y : Operator S) (U V : Exterior h)
    (g k : Test (Rim S)) (f j : Test (Core S)) :
    ⟪product S U g f,actual hh Y (product S V k j)⟫_ℝ =
      (∫ z, g z * k z * ⟪lift f,Y.op z (lift j)⟫_ℝ ∂prior (Rim S)) * coupling U V := by
  rw [product,product,actual,intertwines hh V,attach_inner hh,
    ← (split S).inner_map_map,split_inside,L2.inner_def]
  refine congrArg (· * coupling U V) (integral_congr_ae ?_)
  filter_upwards [combine_ae g f,combine_ae k j,
    Y.operator_ae (split S (lift (combine S k j)))] with z h₁ h₂ h₃
  rw [h₁,h₃,h₂,map_smul,real_inner_smul_left,real_inner_smul_right,mul_assoc]

def base (S : Mask h) (f : Test (Core S)) := product S (anchor h) 1 f

theorem base_inner (hh : 1 ≤ h) (S : Mask h) (f g : Test (Core S)) :
    ⟪base S f,base S g⟫_ℝ = ⟪lift f,lift g⟫_ℝ := by
  rw [base,base,product,product,attach_inner hh,anchor_norm,mul_one,
    ← (split S).inner_map_map,L2.inner_def]
  have ht (u : Test (Core S)) : ⇑(split S (lift (combine S 1 u))) =ᵐ[prior (Rim S)]
      fun _ => lift u := by simpa only [ContinuousMap.one_apply,one_smul] using combine_ae 1 u
  refine Eq.trans (integral_congr_ae (g := fun _ => ⟪lift f,lift g⟫_ℝ) ?_) ?_
  · filter_upwards [ht f,ht g] with z hf hg
    rw [hf,hg]
  simp

theorem base_isometry (hh : 1 ≤ h) (S : Mask h) :
    ∃ R : Space S →ₗᵢ[ℝ] State, ∀ f, R (lift f) = base S f := by
  refine Positive.Disk.transport lift (base S) (fun u hu => ?_) (base_inner hh S)
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  exact Positive.dense.induction_on (p := fun z => ⟪u,z⟫_ℝ = 0) u
    (isClosed_eq (by fun_prop) continuous_const) hu

def inclusion (hh : 1 ≤ h) (S : Mask h) : Space S →ₗᵢ[ℝ] State :=
  (base_isometry hh S).choose

theorem inclusion_apply (hh : 1 ≤ h) (f : Test (Core S)) :
    inclusion hh S (lift f) = base S f := (base_isometry hh S).choose_spec f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
