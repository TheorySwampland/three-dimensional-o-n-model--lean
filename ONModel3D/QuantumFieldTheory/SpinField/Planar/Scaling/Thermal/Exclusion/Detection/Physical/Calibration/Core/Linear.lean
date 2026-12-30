module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra

/-! Real parts of all finite digit matrices acting strictly in the
interior have the required factorization of matrix coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk (Exterior anchor extension attach attach_inner coupling)
open Positive.Disk.Split (Mask Rim Core Outer Space Ensemble combine Operator actual inside)
open Positive.Rank (Patch)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical InnerProductSpace Topology

variable {h : ℕ} {S : Mask h}

open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row in_area)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate)
open Positive.Disk.Split (separate)
open Angle (Within exchange address cell slide)

variable {s : Finset Bit} {x y : Row s}

open Equator.Rigid.Special.Axis.Dilation.Reality (whole)
open Angle (piece)
open Positive.Disk (intertwines anchor_norm)
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h) (hs : Supported S s)

include hh in
theorem unit_pair (x y : Row s) (U V : Exterior h)
    (g k : Positive.Test (Rim S)) (f j : Positive.Test (Core S)) :
    ⟪product S U g f,realPlane hν (piece hν x y) (product S V k j)⟫_ℝ =
      ⟪lift g,lift k⟫_ℝ * (∫ u, hs.kernel (gate x y) f j u ∂prior (Core S)) * coupling U V := by
  rw [← Angle.entry_action hν hh hs.within,product,product,intertwines hh V,attach_inner hh,
    rotation_pair hν hh hs (gate x y)]

private theorem upright_complex (v w : State) :
    ⟪upright hν v,upright hν w⟫_ℂ = (⟪v,w⟫_ℝ : ℂ) := by
  have he := (whole ν).inner_eq (upright hν v) (upright hν w)
  rw [upright_fixed,upright_fixed] at he
  apply Complex.ext
  · exact (upright_inner hν v w).symm.trans (Complex.ofReal_re _).symm
  rw [Complex.ofReal_im]
  exact Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans he.symm)

include hh hs in
theorem matrix_pair (M : Matrix (Row s) (Row s) ℂ) (v : State)
    (V : Exterior h) (k : Positive.Test (Rim S)) (j : Positive.Test (Core S)) :
    ⟪v,realPlane hν (Equator.Loop.Time.Light.Edge.digit hν s M) (product S V k j)⟫_ℝ =
      ∑ x, ∑ y, (M x y).re * ⟪v,realPlane hν (piece hν x y) (product S V k j)⟫_ℝ := by
  rw [realPlane_inner,Equator.Loop.Time.Light.Edge.digit_sum]
  simp only [_root_.sum_apply,_root_.smul_apply,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (⟪upright hν v,M x y • piece hν x y (upright hν (product S V k j))⟫_ℂ).re = _
  erw [inner_smul_right (upright hν v) _ (M x y)]
  rw [realPlane_inner,product,Angle.entry_attach hν hh hs.within,
    upright_complex]
  simp [Complex.mul_re]

include hh hs in
theorem interior_matrix (M : Matrix (Row s) (Row s) ℂ) :
    Interior S (realPlane hν (Equator.Loop.Time.Light.Edge.digit hν s M)) := by
  intro U V g k f j
  rw [matrix_pair hν hh hs,base,base,matrix_pair hν hh hs]
  simp only [Finset.mul_sum,Finset.sum_mul,unit_pair hν hh hs,anchor_norm,mul_one]
  have he : ⟪lift (1 : Positive.Test (Rim S)),lift (1 : Positive.Test (Rim S))⟫_ℝ = 1 := by
    rw [inner_lift]
    simp
  rw [he]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
