module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.KernelContinuous

/-! Gibbs updates disintegrated in finite volume. Conditioning on
the interior projection, and resampling just its two remaining
directions, preserves the law. -/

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

variable {F : SpinConfiguration N → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem inside_updateSample (h : i ≠ j) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) (z : ↥D → Circle) :
    inside D (pr i j (updateSample h τ W z)) = W := by
  funext x
  simp only [inside,pr,updateSample,fillRegion,dite_eq_left x.property,Charge.joined,
    Charge.spinProj_joinSpin]

theorem regenerate_after_update (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) (z : ↥D → Circle) (F : SpinConfiguration N → ℝ) :
    regenerate h β D (pr i j (updateSample h τ W z)) (updateSample h τ W z) F =
      circleIntegral h β τ W F / circleZ h β τ W := by
  rw [regenerate,inside_updateSample]
  simp only [circleIntegral,circleZ,updateSample,weight_fill,fill_twice]

theorem circleIntegral_regenerate (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) (F : SpinConfiguration N → ℝ) :
    circleIntegral h β τ W (fun ξ => regenerate h β D (pr i j ξ) ξ F) =
      circleIntegral h β τ W F := by
  have he : circleIntegral h β τ W (fun ξ => regenerate h β D (pr i j ξ) ξ F) =
      ∫ z, (circleIntegral h β τ W F / circleZ h β τ W) *
        weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z)) ∂XY.product (↥D) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z =>
      congrArg (· * weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z)))
        (regenerate_after_update h β τ W z F))
  rw [he,integral_const_mul]
  exact div_mul_cancel₀ _ (circleZ_pos h β τ W).ne'

theorem integral_regenerate (h : i ≠ j) (hν : IsGibbsState β ν)
    (D : Finset Site) (hf : Continuous F) :
    (∫ τ, regenerate h β D (pr i j τ) τ F ∂ν.toMeasure) = ∫ τ, F τ ∂ν.toMeasure := by
  have hc := continuous_regenerate_pr h β D hf
  exact le_antisymm (gibbs_le_of_circle (Λ := D) h hν hc hf fun τ W =>
    (circleIntegral_regenerate h β τ W F).le) (gibbs_le_of_circle (Λ := D) h hν hf hc
      fun τ W => (circleIntegral_regenerate h β τ W F).ge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
