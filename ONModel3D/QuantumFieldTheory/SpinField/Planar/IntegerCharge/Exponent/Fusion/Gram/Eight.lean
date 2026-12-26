module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.ScaleEight

/-! Pass the two eight-spin estimates to separated points. The same
sequence of meshes works for all subwords of the two inequalities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling Scaling.Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {P Q T U : Point 2 × Point 2}

theorem up (h : Quad.Data ν S z μ Δ α) (hi : Distinct P Q T U) :
    Up (physical ν z) P Q T U := by
  unfold Up
  refine le_of_tendsto_of_tendsto ((b_limit h hi).mul (g_limit h ?_))
    ((((f_limit h ?_).mul (j_limit h ?_)).add ((f_limit h ?_).mul (j_limit h ?_))).add
      ((f_limit h ?_).mul (j_limit h ?_)))
    (Eventually.of_forall fun k => read_up h.free z k P Q T U)
  all_goals simp [Distinct] at hi ⊢; grind only

theorem down (h : Quad.Data ν S z μ Δ α) (hi : Distinct P Q T U) :
    Down (physical ν z) P Q T U := by
  unfold Down
  refine le_of_tendsto_of_tendsto ((f_limit h ?_).mul (f_limit h ?_))
    ((b_limit h hi).add
      (((((g_limit h ?_).mul (j_limit h ?_)).add ((g_limit h ?_).mul (j_limit h ?_))).add
        ((g_limit h ?_).mul (j_limit h ?_))).add ((g_limit h ?_).mul (j_limit h ?_))))
    (Eventually.of_forall fun k => read_down h.free z k P Q T U)
  all_goals simp [Distinct] at hi ⊢; grind only

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
