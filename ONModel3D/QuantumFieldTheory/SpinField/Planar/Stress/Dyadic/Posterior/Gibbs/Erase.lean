module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Definition

/-! Removing or changing reports outside a finite update region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

variable {J : Type} [Fintype J]

theorem conditioned_eq_of_likelihood
    (T : J × Fin 2 → Observable) (hT : ∀ u, Measurable (T u)) (z : J × Fin 2 → ℝ)
    (Λ : Finset Site) (σ : SpinConfiguration 2) {c : ℝ} (hc : 0 < c)
    (he : ∀ η, likelihood S y (fillRegion Λ σ η) = c * likelihood T z (fillRegion Λ σ η)) :
    conditioned S hS y Λ σ = conditioned T hT z Λ σ := by
  have hs := measurable_likelihood hS y
  have ht := measurable_likelihood hT z
  have ha : gibbsAverage Λ (likelihood S y) σ = c * gibbsAverage Λ (likelihood T z) σ := by
    simp only [gibbsAverage_finite hs, gibbsAverage_finite ht, ← integral_patternLaw,
      he, integral_const_mul]
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hu : Measurable fun τ => F τ * likelihood S y τ := F.continuous.measurable.mul hs
  have hv : Measurable fun τ => F τ * likelihood T z τ := F.continuous.measurable.mul ht
  rw [conditioned.integral, conditioned.integral, ha, gibbsAverage_finite hu,
    gibbsAverage_finite hv, ← integral_patternLaw, ← integral_patternLaw]
  simp only [he, mul_left_comm (F _) c, integral_const_mul, mul_div_mul_left _ _ hc.ne']

theorem conditioned_erase
    (T : I × Fin 2 → Observable) (hT : ∀ u, Measurable (T u)) (z : I × Fin 2 → ℝ)
    (Λ : Finset Site) (σ : SpinConfiguration 2)
    (h : ∀ u, (S u = T u ∧ y u = z u) ∨
      (DependsOn (S u) (Λ : Set Site)ᶜ ∧ DependsOn (T u) (Λ : Set Site)ᶜ)) :
    conditioned S hS y Λ σ = conditioned T hT z Λ σ := by
  have hs := likelihood_pos S y σ
  have ht := likelihood_pos T z σ
  refine conditioned_eq_of_likelihood S hS y T hT z Λ σ (div_pos hs ht) fun η => ?_
  rw [div_mul_eq_mul_div, eq_div_iff ht.ne']
  have hf (u : I × Fin 2) :
      (y u - S u (fillRegion Λ σ η)) ^ 2 + (z u - T u σ) ^ 2 =
      (y u - S u σ) ^ 2 + (z u - T u (fillRegion Λ σ η)) ^ 2 := by
    rcases h u with ⟨he, hy⟩ | ⟨h₁, h₂⟩
    · rw [he, hy, add_comm]
    have hσ (i : Site) (hi : i ∈ (Λ : Set Site)ᶜ) : fillRegion Λ σ η i = σ i := by
      simp only [fillRegion, dite_eq_right (show i ∉ Λ from hi)]
    rw [h₁ hσ, h₂ hσ]
  have ha := Finset.sum_congr (show (Finset.univ : Finset (I × Fin 2)) = Finset.univ from rfl)
    (fun u _ => hf u)
  simp only [Finset.sum_add_distrib] at ha
  unfold likelihood
  rw [← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by linarith only [ha])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
