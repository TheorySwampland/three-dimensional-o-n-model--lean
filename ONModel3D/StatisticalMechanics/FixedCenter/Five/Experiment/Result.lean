module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment.Observation

/-! Uniform prediction inequalities on a conditional interpolation slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment

/-- Choose one gradient for the given slice and predict its velocity at
every observation scale. The constant does not depend on the slice, the
graph size or the number of replicas. -/
theorem prediction (D CL : ℝ) (hD : 0 ≤ D) (hCL : 1 ≤ CL) :
    ∃ C : ℝ, 0 < C ∧ Passage.Prediction D CL C := by
  have hc := zero_le_one.trans hCL
  refine ⟨coefficient D CL, coefficient_pos hD hc, ?_⟩
  intro V E _ _ _ u v J s₀ d t b h Y π y L K M s R a
  obtain ⟨g, hg⟩ := Tangent.gradient a.toReady (interior_time a)
  exact ⟨reading a g, work_nonneg a hg, fun σ _ => reading_nonneg a hg σ,
    price_bound a, initial a hg hc, fun _ hσ _ => increment a hg hc hσ, fine a hg⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment
end
