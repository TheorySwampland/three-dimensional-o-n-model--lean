module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Orbit
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! The divergence of a tensor with values in a Hilbert space. It can be
computed in any orthonormal frame. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Filter QFTInfra.Foundation
open Stress (Tensor)
open Radial (Plane upper)
open scoped Topology Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tensor evaluated on two directions. -/
@[expose] def paired (T : Point 2 → Fin 3 → Fin 3 → E) (x u v : Point 2) : E :=
  ∑ i, ∑ j, (u i * v j) • T x i j

/-- The divergence in the first index, along a direction of the second. -/
@[expose] def divergence (T : Point 2 → Fin 3 → Fin 3 → E) (x v : Point 2) : E :=
  ∑ a, fderiv ℝ (fun x => paired T x (Pi.single a 1) v) x (Pi.single a 1)

variable {T : Point 2 → Fin 3 → Fin 3 → E} {x : Point 2}

theorem paired_differentiable (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) (u v : Point 2) :
    DifferentiableAt ℝ (fun x => paired T x u v) x :=
  DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hT i j).const_smul (u i * v j)

private theorem paired_fderiv (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) (u v w : Point 2) :
    fderiv ℝ (fun x => paired T x u v) x w =
      ∑ i, ∑ j, (u i * v j) • fderiv ℝ (fun x => T x i j) x w := by
  have h : HasFDerivAt (fun x => paired T x u v)
      (∑ i, ∑ j, (u i * v j) • fderiv ℝ (fun x => T x i j) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (hT i j).hasFDerivAt.const_smul (u i * v j)
  rw [h.fderiv]
  simp only [sum_apply,smul_apply]

theorem divergence_eq (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) (v : Point 2) :
    divergence T x v = ∑ a, ∑ j, v j • fderiv ℝ (fun x => T x a j) x (Pi.single a 1) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [paired_fderiv hT,Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun j _ => by rw [Pi.single_eq_same,one_mul]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- The divergence in the frame of the columns of an orthogonal matrix. -/
theorem divergence_frame (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) (v : Point 2)
    (O : Tensor) (hO : O * Oᵀ = 1) :
    ∑ a, fderiv ℝ (fun x => paired T x (O *ᵥ Pi.single a 1) v) x (O *ᵥ Pi.single a 1) =
      divergence T x v := by
  rw [divergence_eq hT]
  have hc (a b : Fin 3) : (O *ᵥ Pi.single a 1) b = O b a := by simp
  have hv (a : Fin 3) (L : Point 2 →L[ℝ] E) : L (O *ᵥ Pi.single a 1) = ∑ b, O b a • L (Pi.single b 1) := by
    have h : O *ᵥ Pi.single a 1 = ∑ b, O b a • (Pi.single b 1 : Point 2) := by
      funext l
      rw [hc,Finset.sum_apply]
      simp [Pi.single_apply]
    rw [h,map_sum]
    exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
  have ho (i b : Fin 3) : ∑ a, O i a * O b a = if i = b then 1 else 0 := by
    have h := congrFun (congrFun hO i) b
    rwa [Matrix.mul_apply,Matrix.one_apply] at h
  simp only [paired_fderiv hT,hc,hv,Finset.smul_sum,smul_smul]
  calc
    _ = ∑ i, ∑ j, ∑ b, (∑ a, O i a * O b a) • (v j • fderiv ℝ (fun x => T x i j) x (Pi.single b 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul]
      congr 1
      ring
    _ = _ := by
      simp only [ho,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
