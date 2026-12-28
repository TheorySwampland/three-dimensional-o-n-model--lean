module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exponential

/-!
# Passing an integral square bound through a pointwise difference quotient
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem square_limit {f : ℝ → X → ℝ} {g : X → ℝ} {C : ℝ}
    (hf : ∀ t, Continuous (f t)) (hg : Continuous g)
    (ht : ∀ x, Tendsto (fun t => f t x ^ 2) (𝓝[≠] 0) (𝓝 (g x ^ 2)))
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), (∫ x, f t x ^ 2 ∂μ) ≤ C)
    (hc : 0 ≤ C) :
    (∫ x, g x ^ 2 ∂μ) ≤ C := by
  have h := lintegral_liminf_le (μ := μ) (u := 𝓝[≠] (0:ℝ))
    (f := fun t x => ‖f t x ^ 2‖ₑ) fun t => ((hf t).pow 2).measurable.eNorm
  have he : (∫⁻ x, ‖g x ^ 2‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    refine le_trans (lintegral_congr_ae ?_).le (h.trans ?_)
    · exact Eventually.of_forall fun x => (ht x).eNorm.liminf_eq.symm
    refine le_trans (b := liminf (fun _ : ℝ => ENNReal.ofReal C) (𝓝[≠] 0))
      (liminf_le_liminf ?_) (by simp)
    filter_upwards [hb] with t htb
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (f := fun x => f t x ^ 2)
      (((hf t).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _) :
        Integrable (fun x => f t x ^ 2) μ)]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using! ENNReal.ofReal_le_ofReal htb
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (f := fun x => g x ^ 2)
    ((hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _) :
      Integrable (fun x => g x ^ 2) μ)] at he
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using!
    (ENNReal.ofReal_le_ofReal_iff hc).mp he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
