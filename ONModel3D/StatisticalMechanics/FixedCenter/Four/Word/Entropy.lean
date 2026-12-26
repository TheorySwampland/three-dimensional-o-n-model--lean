module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Phase
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The entropy and partition increment of the auxiliary circle law.
Their sum is the mean of the added interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}

abbrev auxiliaryLaw (A : E → ℝ) (b : J → ℝ) := law (Sum.elim χ ξ) (Sum.elim A b)

theorem auxiliary_ac (A : E → ℝ) (b : J → ℝ) : auxiliaryLaw χ ξ A b ≪ law χ A := by
  rw [auxiliaryLaw, ← law_tilted]
  exact tilted_absolutelyContinuous _ _

theorem auxiliary_llr (A : E → ℝ) (b : J → ℝ) :
    llr (auxiliaryLaw χ ξ A b) (law χ A) =ᵐ[auxiliaryLaw χ ξ A b]
      fun θ => score ξ b 1 θ - Real.log (∫ η, XY.angleWeight ξ b 1 η ∂law χ A) := by
  apply (auxiliary_ac χ ξ A b).ae_le
  rw [auxiliaryLaw, ← law_tilted]
  exact log_rnDeriv_tilted_left_self (integrable_score_exp ξ b 1)

theorem auxiliary_llr_integrable (A : E → ℝ) (b : J → ℝ) :
    Integrable (llr (auxiliaryLaw χ ξ A b) (law χ A)) (auxiliaryLaw χ ξ A b) := by
  rw [integrable_congr (auxiliary_llr χ ξ A b)]
  exact ((continuous_score ξ b 1).sub continuous_const).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem auxiliary_entropy (A : E → ℝ) (b : J → ℝ) :
    (∫ θ, llr (auxiliaryLaw χ ξ A b) (law χ A) θ ∂auxiliaryLaw χ ξ A b) =
      (∑ j, b j * auxiliary χ ξ A b (ξ j)) -
        Real.log (∫ η, XY.angleWeight ξ b 1 η ∂law χ A) := by
  have hi : Integrable (score ξ b 1) (auxiliaryLaw χ ξ A b) :=
    (continuous_score ξ b 1).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_congr_ae (auxiliary_llr χ ξ A b), integral_sub hi (integrable_const _),
    integral_const, probReal_univ, one_smul, auxiliaryLaw, integral_score]
  rfl

theorem auxiliary_entropy_le (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) :
    (∫ θ, llr (auxiliaryLaw χ ξ A b) (law χ A) θ ∂auxiliaryLaw χ ξ A b) ≤
      ∑ j, b j * auxiliary χ ξ A b (ξ j) := by
  rw [auxiliary_entropy]
  exact sub_le_self _ (Real.log_nonneg (one_le_angle_mean χ ξ hA hb))

theorem phase_log_le (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) (v : J → Circle) :
    Real.log (∫ θ, XY.angleWeight ξ b v θ ∂law χ A) ≤
      ∑ j, b j * auxiliary χ ξ A b (ξ j) := by
  refine (Real.log_le_log (angle_mean_pos χ ξ A b v) (phase_le χ ξ hA hb v)).trans ?_
  have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg
    (auxiliary_ac χ ξ A b) (auxiliary_llr_integrable χ ξ A b)
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, auxiliary_entropy] at h
  exact sub_nonneg.mp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
