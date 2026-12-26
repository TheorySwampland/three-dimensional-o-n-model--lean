module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Kernel

/-! Carry convergence and the value of the sum together while collecting
the endpoint choices of two crossings. No positivity of the rates is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open Collision.Group (Payoff SummableAt mix)

variable {I J : Type} [Fintype I] [Fintype J]

theorem mix_family {w : I → ℝ} (F : J → Payoff I) (R : J → ℝ)
    (h : ∀ j, SummableAt w (F j) ∧ mix w (F j) = R j) :
    SummableAt w (fun a b => ∑ j, F j a b) ∧
      mix w (fun a b => ∑ j, F j a b) = ∑ j, R j := by
  have hf (j) (_ : j ∈ Finset.univ) := (h j).1
  exact ⟨SummableAt.finsetSum _ F hf,(Group.mix_finsetSum _ F hf).trans
    (Finset.sum_congr rfl fun j _ => (h j).2)⟩

theorem mix_four (w : I → ℝ) (F : I → I → I → I → Payoff I)
    (R : I → I → I → I → ℝ)
    (h : ∀ h i k j, SummableAt w (F h i k j) ∧ mix w (F h i k j) = R h i k j) :
    SummableAt w (fun a b => ∑ h, ∑ i, ∑ k, ∑ j, F h i k j a b) ∧
      mix w (fun a b => ∑ h, ∑ i, ∑ k, ∑ j, F h i k j a b) =
        ∑ h, ∑ i, ∑ k, ∑ j, R h i k j :=
  mix_family (fun r a b => ∑ i, ∑ k, ∑ j, F r i k j a b)
    (fun r => ∑ i, ∑ k, ∑ j, R r i k j) fun r =>
  mix_family (fun i a b => ∑ k, ∑ j, F r i k j a b)
    (fun i => ∑ k, ∑ j, R r i k j) fun i =>
  mix_family (fun k a b => ∑ j, F r i k j a b)
    (fun k => ∑ j, R r i k j) fun k =>
  mix_family (F r i k) (R r i k) (h r i k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
