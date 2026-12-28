module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Rotation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The derivative of the clock contributes exactly a rank-one
matrix. Its determinant is the same scalar that transports the volume
form in the corrected field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {v w : Point 2} {a : Point 2 →L[ℝ] ℝ} {t : ℝ}

def row (a : Point 2 →L[ℝ] ℝ) (t : ℝ) : Point 2 :=
  fun j => t * a (axis j)

def update (a : Point 2 →L[ℝ] ℝ) (v : Point 2) (t : ℝ) : Stress.Tensor :=
  1 + vecMulVec v (row a t)

theorem row_dot (a : Point 2 →L[ℝ] ℝ) (t : ℝ) (w : Point 2) :
    row a t ⬝ᵥ w = t * a w := by
  rw [dotProduct_comm,← Stress.ward_directional a w,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem update_mul (a : Point 2 →L[ℝ] ℝ) (v : Point 2) (t : ℝ) (w : Point 2) :
    update a v t *ᵥ w = shift a v t w := by
  rw [update,add_mulVec,one_mulVec,vecMulVec_mulVec,row_dot]
  funext k
  simp only [shift,Pi.add_apply,Pi.smul_apply,op_smul_eq_mul,smul_eq_mul]
  rw [mul_comm]

theorem det_update (a : Point 2 →L[ℝ] ℝ) (v : Point 2) (t : ℝ) :
    det (update a v t) = ratio a v t := by
  rw [update,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,row_dot]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
