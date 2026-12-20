module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Prediction

/-! Integrate comparisons at fixed finite-volume projection, then use
the two original DLR equations, one per test function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration N)} {F G : SpinConfiguration N → ℝ}

def circleIntegral (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (U : ↥Λ → Disc i j) (F : SpinConfiguration N → ℝ) : ℝ :=
  ∫ z, F (updateSample h τ U z) *
    weight β Λ (fun x => (τ x).val) (Charge.joined (↥Λ) h (U,z)) ∂XY.product (↥Λ)

theorem update_integral (h : i ≠ j) (β : ℝ) (Λ : Finset Site)
    (τ : SpinConfiguration N) (hf : Continuous F) :
    (∫ ξ, F ξ ∂(updateLaw β Λ τ).toMeasure) =
    (∫ U, circleIntegral h β τ U F ∂Charge.discProduct i j (↥Λ)) /
      ∫ η, weight β Λ (fun x => (τ x).val) η ∂reference N Λ := by
  refine (integral_updateLaw β Λ τ (⟨F,hf⟩ : C(SpinConfiguration N,ℝ))).trans ?_
  exact congrArg (· / ∫ η, weight β Λ (fun x => (τ x).val) η ∂reference N Λ)
    (Charge.integral_joined (↥Λ) h (F := fun η => F (fillRegion Λ τ η) *
        weight β Λ (fun x => (τ x).val) η)
      ((hf.comp (continuous_fill Λ τ)).mul (continuous_weight _ _ _)))

theorem integrable_circleIntegral (h : i ≠ j) (β : ℝ) (Λ : Finset Site)
    (τ : SpinConfiguration N) (hf : Continuous F) :
    Integrable (fun U => circleIntegral h β τ U F) (Charge.discProduct i j (↥Λ)) := by
  have hi : Integrable (fun η => F (fillRegion Λ τ η) *
      weight β Λ (fun x => (τ x).val) η) (spinProduct N (↥Λ)) :=
    ((hf.comp (continuous_fill Λ τ)).mul
      (continuous_weight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact ((Charge.joined_preserving (↥Λ) h).integrable_comp_of_integrable hi).integral_prod_left

theorem gibbs_le_of_circle (h : i ≠ j) (hν : IsGibbsState β ν)
    (hf : Continuous F) (hg : Continuous G)
    (hc : ∀ (τ : SpinConfiguration N) (U : ↥Λ → Disc i j),
      circleIntegral h β τ U F ≤ circleIntegral h β τ U G) :
    (∫ ξ, F ξ ∂ν.toMeasure) ≤ ∫ ξ, G ξ ∂ν.toMeasure := by
  have hi : Integrable F ν.toMeasure := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable G ν.toMeasure := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_update_of_gibbs hν Λ hi,integral_update_of_gibbs hν Λ hj]
  refine integral_mono (integrable_update_of_gibbs hν Λ hi)
    (integrable_update_of_gibbs hν Λ hj) fun τ => ?_
  rw [update_integral h β Λ τ hf,update_integral h β Λ τ hg]
  exact div_le_div_of_nonneg_right (integral_mono
    (integrable_circleIntegral h β Λ τ hf) (integrable_circleIntegral h β Λ τ hg)
    (hc τ)) (StatisticalMechanics.partition_pos _ _ _).le

theorem circle_compare (h : i ≠ j) (τ : SpinConfiguration N) (U : ↥Λ → Disc i j)
    (hf : Continuous F) (hg : Continuous G) {A B : (↥Λ → I) → ℝ}
    (ha : ∀ t b c, F (sample h τ U t b c) = A t)
    (hb : ∀ t b c, G (sample h τ U t b c) = B t)
    (hc : let p := density (D := Λ) β Λ (length (extend τ U)) (coordinate i τ) (coordinate j τ)
          (∫ t, A t * p t ∂prior Λ) ≤ ∫ t, B t * p t ∂prior Λ) :
    circleIntegral h β τ U F ≤ circleIntegral h β τ U G := by
  apply le_of_mul_le_mul_left _ (signCount_pos (↥Λ))
  unfold circleIntegral
  rw [integral_fixed h τ U β hf ha,integral_fixed h τ U β hg hb]
  exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
