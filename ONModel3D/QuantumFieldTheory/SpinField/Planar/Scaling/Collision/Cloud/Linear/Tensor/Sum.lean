module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! The four lists of windows in a tensor are drawn independently.
Each draw retains its copy and its sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose)

theorem sum_tensor (P N Q R : List Dose) (F : Term → ℝ) :
    sum (tensor P N Q R) F = sample P (fun p => sample N (fun n =>
      sample Q (fun q => sample R (fun r =>
        F (legs true p ++ legs false q, legs true n ++ legs false r))))) := by
  simp only [tensor, sum_act, sum_draw, basis, sum_pure]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
