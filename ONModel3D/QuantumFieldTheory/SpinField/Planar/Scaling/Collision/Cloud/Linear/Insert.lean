module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Insert.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.Sum

/-! A vertical insertion samples a single shared site. Placing the
corresponding atom in each tensor factor changes only the order within
one of the two lists. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose)

theorem insert_true (i : Site) (P N Q R : List Dose) :
    Same (insertAt i true (tensor P N Q R)) (tensor (atom i :: P) N Q (atom i :: R)) := by
  intro f hf
  simp only [sum_insertAt, sum_tensor, sample_atom]
  refine sample_congr fun p _ => sample_congr fun n _ =>
    sample_congr fun q _ => sample_congr fun r _ => ?_
  exact hf (.refl _) List.perm_middle.symm

theorem insert_false (i : Site) (P N Q R : List Dose) :
    Same (insertAt i false (tensor P N Q R)) (tensor P (atom i :: N) (atom i :: Q) R) := by
  intro f hf
  simp only [sum_insertAt, sum_tensor, sample_atom]
  refine sample_congr fun p _ => sample_congr fun n _ =>
    sample_congr fun q _ => sample_congr fun r _ => ?_
  exact hf List.perm_middle.symm (.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
