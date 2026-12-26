module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Alignment
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Entropy

/-! The phase-aligned variational test. The entropy of the auxiliary law
may be retained on the left hand side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}
variable {ν : Measure (V → Circle)} [IsProbabilityMeasure ν]

theorem prediction_log (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j)
    (hν : ν ≪ law χ A) (hi : Integrable (llr ν (law χ A)) ν) :
    (∑ j, b j * ‖prediction ν (ξ j)‖) ≤ (∫ θ, llr ν (law χ A) θ ∂ν) +
      Real.log (∫ θ, XY.angleWeight ξ b 1 θ ∂law χ A) := by
  let v (j : J) := align (prediction ν (ξ j))
  have hm := (Five.Change.Moment.log (ν := law χ A) (integrable_score_exp ξ b v)).mono
    (Real.log_le_log (angle_mean_pos χ ξ A b v) (phase_le χ ξ hA hb v))
  have ht : Integrable (score ξ b v) ν :=
    (continuous_score ξ b v).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := (Five.Change.Relative.of_ac hν hi).variation hm ht (ae_of_all _ fun _ => le_rfl)
  rw [← integral_aligned, add_comm]
  exact hc

theorem prediction_entropy (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j)
    (hν : ν ≪ law χ A) (hi : Integrable (llr ν (law χ A)) ν) :
    (∑ j, b j * ‖prediction ν (ξ j)‖) +
      (∫ θ, llr (auxiliaryLaw χ ξ A b) (law χ A) θ ∂auxiliaryLaw χ ξ A b) ≤
      (∫ θ, llr ν (law χ A) θ ∂ν) + ∑ j, b j * auxiliary χ ξ A b (ξ j) := by
  rw [auxiliary_entropy]
  linarith only [prediction_log χ ξ hA hb hν hi]

theorem prediction_bound (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j)
    (hν : ν ≪ law χ A) (hi : Integrable (llr ν (law χ A)) ν) :
    (∑ j, b j * ‖prediction ν (ξ j)‖) ≤
      (∫ θ, llr ν (law χ A) θ ∂ν) + ∑ j, b j * auxiliary χ ξ A b (ξ j) :=
  (prediction_log χ ξ hA hb hν hi).trans (add_le_add_right (phase_log_le χ ξ hA hb 1) _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
