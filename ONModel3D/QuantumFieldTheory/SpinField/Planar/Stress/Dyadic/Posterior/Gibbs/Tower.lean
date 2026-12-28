module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Definition

/-! Nested and infinite-volume consistency of the Gibbs posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

open LayerBridge.Surface

variable {Λ Λ' : Finset Site} {F : Observable} {A : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

include hS in
theorem likelihood_bounded : IsBoundedObservable (likelihood S y) :=
  ⟨measurable_likelihood hS y, 1, fun x => (abs_of_pos (likelihood_pos S y x)).trans_le
    (likelihood_le_one S y x)⟩

theorem conditioned.test (Λ : Finset Site) (hF : Gap.Report.Test F A) :
    Gap.Report.Test (fun σ => ∫ τ, F τ ∂(conditioned S hS y Λ σ).toMeasure) A := by
  have hm := hF.1.stronglyMeasurable.integral_kernel (κ := conditioned.kernel S hS y Λ)
  exact ⟨hm.measurable, fun σ => hF.mean _⟩

theorem conditioned.integral_fill (Λ : Finset Site) (hF : Measurable F)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    (∫ τ, F τ ∂(conditioned S hS y Λ (fillRegion Λ σ η)).toMeasure) =
      ∫ τ, F τ ∂(conditioned S hS y Λ σ).toMeasure := by
  have hl := measurable_likelihood hS y
  rw [conditioned.integral, conditioned.integral, gibbsAverage_fill
    (X := fun τ => F τ * likelihood S y τ) (hF.mul hl),
    gibbsAverage_fill hl]

theorem conditioned.updates (hu : Updates betaChi Λ ν) (hF : Gap.Report.Test F A) :
    (∫ σ, ∫ τ, F τ ∂(conditioned S hS y Λ σ).toMeasure
        ∂Heat.post ν.toMeasure (table S) 1 y) =
      ∫ τ, F τ ∂Heat.post ν.toMeasure (table S) 1 y := by
  let L := likelihood S y
  let G := fun σ => ∫ τ, F τ ∂(conditioned S hS y Λ σ).toMeasure
  have hl := likelihood_bounded S hS y
  have hf : IsBoundedObservable F := ⟨hF.1, A, hF.2⟩
  have ht := conditioned.test S hS y Λ hF
  have hg : IsBoundedObservable G := ⟨ht.1, A, ht.2⟩
  have he (σ) : gibbsAverage Λ (fun τ => G τ * L τ) σ =
      gibbsAverage Λ (fun τ => F τ * L τ) σ := by
    have hc : gibbsAverage Λ (fun τ => G τ * L τ) σ = G σ * gibbsAverage Λ L σ := by
      have hf' (η) : G (fillRegion Λ σ η) = G σ := conditioned.integral_fill S hS y Λ hF.1 σ η
      simp only [gibbsAverage_finite (hg.mul hl).1, gibbsAverage_finite hl.1,
        ← integral_patternLaw, hf', integral_const_mul, L]
    rw [hc]
    have hp : 0 < gibbsAverage Λ L σ := evidence_pos _ hS y
    exact congrArg (· * gibbsAverage Λ L σ) (conditioned.integral S hS y Λ σ F) |>.trans
      (div_mul_cancel₀ _ hp.ne')
  rw [← posterior_eq_integral ν hS y, ← posterior_eq_integral ν hS y]
  unfold posterior
  apply congrArg (· / _)
  exact (hu.integral ((hg.mul hl).integrable ν)).trans ((integral_congr_ae
    (.of_forall he)).trans (hu.integral ((hf.mul hl).integrable ν)).symm)

theorem conditioned.tower (h : Λ' ⊆ Λ) (σ : SpinConfiguration 2)
    (hF : Gap.Report.Test F A) :
    (∫ τ, ∫ ξ, F ξ ∂(conditioned S hS y Λ' τ).toMeasure
        ∂(conditioned S hS y Λ σ).toMeasure) =
      ∫ ξ, F ξ ∂(conditioned S hS y Λ σ).toMeasure :=
  conditioned.updates S hS y (LayerBridge.Exterior.updates_kernel betaChi h σ) hF

theorem conditioned.gibbs (hν : IsGibbsState betaChi ν) (Λ : Finset Site)
    (hF : Gap.Report.Test F A) :
    (∫ σ, ∫ τ, F τ ∂(conditioned S hS y Λ σ).toMeasure
        ∂Heat.post ν.toMeasure (table S) 1 y) =
      ∫ τ, F τ ∂Heat.post ν.toMeasure (table S) 1 y :=
  conditioned.updates S hS y (ν := ν) (Λ := Λ)
    ((gibbs_iff_specification betaChi ν).mp hν Λ) hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
