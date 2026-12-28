module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor

/-! Contraction with an invariant tensor removes the simultaneous
rotation of the labels in one of the two words. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

theorem Invariant.contract {m n : ℕ} {c : Color n → ℝ} (hc : Invariant c)
    (A : Color m → Color n → ℝ)
    (ha : ∀ (U : Frame) i j, A i j = ∑ k, ∑ l,
      coefficient U i k * coefficient U j l * A k l) :
    Invariant (fun i => ∑ j, c j * A i j) := by
  intro U i
  calc
    _ = ∑ j, c j * ∑ k, ∑ l,
        coefficient U i k * coefficient U j l * A k l := by
      exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (ha U i j)
    _ = ∑ k, ∑ l, coefficient U i k * (∑ j, c j * coefficient U j l) * A k l := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      ac_rfl
    _ = _ := by simp only [hc.column, Finset.mul_sum, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
