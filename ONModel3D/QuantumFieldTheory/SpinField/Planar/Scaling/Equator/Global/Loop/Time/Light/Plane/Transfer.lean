module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Map
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The finite comparison of a whole-plane transfer operator -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

variable (A : Whole ν →L[ℂ] Whole ν) (p : Index)

def transfer : Wave.Layer p →L[ℂ] Wave.Layer p :=
  (restrict ν p).comp (A.comp (restrict ν p).adjoint)

theorem transfer_apply (x : Wave.Layer p) :
    transfer A p x = restrict ν p (A ((restrict ν p).adjoint x)) := rfl

theorem transfer_positive (ha : A.IsPositive) : (transfer A p).IsPositive :=
  ha.conj_adjoint (restrict ν p)

theorem transfer_norm : ‖transfer A p‖ ≤ ‖A‖ := by
  refine ((restrict ν p).opNorm_comp_le (A.comp (restrict ν p).adjoint)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν p)).trans ?_)
  refine (A.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact restrict_bound ν p

theorem transfer_error (ha : ‖A‖ ≤ 1) (x : Whole ν) :
    ‖transfer A p (restrict ν p x) - restrict ν p (A x)‖ ≤
      ‖(restrict ν p).adjoint (restrict ν p x) - x‖ := by
  rw [transfer_apply,← map_sub,← map_sub]
  exact (((restrict ν p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν p))).trans
      ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
