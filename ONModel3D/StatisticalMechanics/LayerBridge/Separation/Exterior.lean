module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Conditional

/-! The angular density with the original exterior spins fixed, for
os/vector/bridge.md, lines 61 and 69. The interior test depends only
on the prescribed projection and the angles in the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (pr continuous_pr)
open Amplitude (inside circleZ circleZ_pos updateSample)

variable {N : ℕ+} {i j : Fin N} (hij : i ≠ j) (β : ℝ) (D : Finset Site)

def conditionalDensity (σ : SpinConfiguration N) : C(↥D → Circle, ℝ) :=
  ⟨fun z => weight β D (fun x => (σ x).val)
    (Charge.joined (↥D) hij (inside D (pr i j σ), z)) / circleZ hij β σ (inside D (pr i j σ)),
    (Amplitude.continuous_circleWeight hij β σ (inside D (pr i j σ))).div_const _⟩

theorem conditionalDensity_pos (σ : SpinConfiguration N) (z : ↥D → Circle) :
    0 < conditionalDensity hij β D σ z :=
  div_pos (Real.exp_pos _) (circleZ_pos _ _ _ _)

theorem integral_conditionalDensity_one (σ : SpinConfiguration N) :
    (∫ z, conditionalDensity hij β D σ z ∂XY.product (↥D)) = 1 := by
  simp only [conditionalDensity, ContinuousMap.coe_mk, integral_div]
  exact div_self (circleZ_pos hij β σ (inside D (pr i j σ))).ne'

private theorem continuous_exteriorWeight :
    Continuous (fun p : SpinConfiguration N × (↥D → Circle) =>
      weight β D (fun x => (p.1 x).val)
        (Charge.joined (↥D) hij (inside D (pr i j p.1), p.2))) := by
  refine continuous_weight_param (Λ := D) (continuous_const (y := β)) ?_ ?_
  · exact continuous_pi fun x => continuous_subtypeVal.comp
      ((continuous_apply x).comp continuous_fst)
  · exact (Charge.continuous_joined (↥D) hij).comp
      (((Amplitude.continuous_inside i j D).comp
        ((continuous_pr i j).comp continuous_fst)).prodMk continuous_snd)

private theorem continuous_exteriorZ :
    Continuous (fun σ => circleZ hij β σ (inside D (pr i j σ))) := by
  simpa only [Measure.restrict_univ, circleZ] using
    continuous_parametric_integral_of_continuous (μ := XY.product (↥D))
      (f := fun (σ : SpinConfiguration N) (z : ↥D → Circle) => weight β D (fun x => (σ x).val)
        (Charge.joined (↥D) hij (inside D (pr i j σ), z)))
      (continuous_exteriorWeight hij β D) isCompact_univ

theorem continuous_conditionalDensity_apply :
    Continuous (fun p : SpinConfiguration N × (↥D → Circle) =>
      conditionalDensity hij β D p.1 p.2) := by
  simp only [conditionalDensity, ContinuousMap.coe_mk]
  refine (continuous_exteriorWeight hij β D).div ?_ ?_
  · exact (continuous_exteriorZ hij β D).comp continuous_fst
  · exact fun p => (circleZ_pos hij β p.1 (inside D (pr i j p.1))).ne'

theorem continuous_conditionalDensity : Continuous (conditionalDensity hij β D) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_conditionalDensity_apply hij β D)

theorem sampleTest_conditionalDensity (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ τ, (∀ x ∈ D, σ x = τ x) → H σ = H τ) (σ : SpinConfiguration N) :
    (∫ z, Patch.sampleTest hij D H (pr i j σ) z * conditionalDensity hij β D σ z
      ∂XY.product (↥D)) = Amplitude.regenerate hij β D (pr i j σ) σ H := by
  have he (z : ↥D → Circle) : Patch.sampleTest hij D H (pr i j σ) z =
      H (updateSample hij σ (inside D (pr i j σ)) z) := by
    apply hH
    intro x hx
    rw [updateSample, updateSample, fillRegion, fillRegion, dite_eq_left hx, dite_eq_left hx]
  simp only [he, conditionalDensity, ContinuousMap.coe_mk, ← mul_div_assoc, integral_div,
    Amplitude.regenerate, Amplitude.circleIntegral]

theorem integral_conditionalDensity {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hg : IsGibbsState β μ) (D : Finset Site) (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ τ, (∀ x ∈ D, σ x = τ x) → H σ = H τ) :
    (∫ σ, H σ ∂μ.toMeasure) =
      ∫ σ, ∫ z, Patch.sampleTest hij D H (pr i j σ) z * conditionalDensity hij β D σ z
        ∂XY.product (↥D) ∂μ.toMeasure := by
  simp_rw [sampleTest_conditionalDensity hij β D H hH]
  exact (Amplitude.integral_regenerate hij hg D H.continuous).symm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
