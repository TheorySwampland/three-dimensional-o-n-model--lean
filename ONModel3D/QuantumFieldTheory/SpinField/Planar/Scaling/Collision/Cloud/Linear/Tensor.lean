module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.Sum

/-! Independent replicas give a product of single-layer pairings
after all labels on both sides of the plane have been sampled. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian
open Replica.Free (Dose)

theorem inner_tensor {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (P N Q R A B C D : List Dose) :
    inner ν z n i k (tensor P N Q R) (tensor A B C D) =
      one ν z n i k P N A B * one ν z n i k Q R C D := by
  simp only [inner, sum_tensor, gram_legs hν, one_sample, sample_const_mul, sample_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
