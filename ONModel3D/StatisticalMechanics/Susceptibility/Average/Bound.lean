module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Reduce
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Weaken

/-! Uniform weak-field loss on the finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

/-- The angular inequality in a nonnegative inhomogeneous field, with
parameters available to optimize after averaging the radii. -/
theorem planar {L : ℝ} (hL : 0 ≤ L) : ∃ C : ℝ, 0 < C ∧ Planar L C := by
  have hk := Degree.allowance_pos hL 1
  refine ⟨4 * Degree.allowance L 1 * Rotor.factor L,
    mul_pos (by positivity) (Rotor.factor_pos L), ?_⟩
  intro V E _ _ _ R h t ht
  exact R.loss_le h hL (by positivity) (R.propagate_of_drop (R.drop h)) ht

/-- Finite weak-field differential bound, disorder/average.md (2) in the
normalization of disorder/gap.md (5), with the orthogonal field present. -/
theorem bound (N : ℕ+) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (A : Frame N V E D) (f : V → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      A.delta f ≤ C * ∑ x, (A.m f x) ^ (16 / 5 : ℝ) :=
  of_planar N D (planar (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
