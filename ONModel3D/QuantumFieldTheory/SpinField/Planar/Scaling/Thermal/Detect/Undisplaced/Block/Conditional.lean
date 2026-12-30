module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update

/-! Gibbs posteriors of a noisy table at an arbitrary coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

variable (β) in
def conditioned (Λ : Finset Site) (σ : SpinConfiguration 2) :
    ProbabilityMeasure (SpinConfiguration 2) :=
  ⟨Heat.post (updateLaw β Λ σ).toMeasure (table S) 1 y,
    Heat.probability_post _ (measurable_table hS) one_pos y⟩

theorem measurable_conditioned_measure (Λ : Finset Site) :
    Measurable fun σ => (conditioned β S hS y Λ σ).toMeasure := by
  have hm := measurable_image (P := updateLaw (N := 2) β Λ)
    (specification 2 β Λ) (fun _ => rfl) hS (y := fun _ => y) measurable_const
    (F := fun _ => id) measurable_snd
  simp only [image, Measure.map_id] at hm
  exact hm

variable (β) in
def conditioned.kernel (Λ : Finset Site) :
    Kernel (SpinConfiguration 2) (SpinConfiguration 2) :=
  ⟨fun σ => (conditioned β S hS y Λ σ).toMeasure, measurable_conditioned_measure S hS y Λ⟩

theorem conditioned.fixed (Λ : Finset Site) (σ : SpinConfiguration 2) :
    ∀ᵐ τ ∂(conditioned β S hS y Λ σ).toMeasure, ∀ x ∉ Λ, τ x = σ x := by
  have ha : (conditioned β S hS y Λ σ).toMeasure ≪ (updateLaw β Λ σ).toMeasure :=
    withDensity_absolutelyContinuous _ _
  apply ha.ae_le
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map]
  refine ae_all_iff.mpr fun x => ?_
  by_cases hx : x ∈ Λ
  · exact .of_forall fun _ h => (h hx).elim
  simp only [hx, not_false_eq_true, forall_const]
  refine (ae_map_iff (continuous_fill Λ σ).measurable.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).mpr ?_
  exact .of_forall fun _ => by simp [fillRegion, hx]

theorem conditioned.integral (Λ : Finset Site) (σ : SpinConfiguration 2) (X : Observable) :
    (∫ τ, X τ ∂(conditioned β S hS y Λ σ).toMeasure) =
      gibbsAverage β Λ (fun τ => X τ * likelihood S y τ) σ / gibbsAverage β Λ (likelihood S y) σ :=
  (posterior_eq_integral (updateLaw β Λ σ) hS y X).symm

end

section

variable {β : ℝ}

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
    conditioned β S hS y Λ σ = conditioned β T hT z Λ σ := by
  have hs := measurable_likelihood hS y
  have ht := measurable_likelihood hT z
  have ha : gibbsAverage β Λ (likelihood S y) σ = c * gibbsAverage β Λ (likelihood T z) σ := by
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
    conditioned β S hS y Λ σ = conditioned β T hT z Λ σ := by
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

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory

variable {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

open LayerBridge.Surface

variable {Λ Λ' : Finset Site} {F : Observable} {A : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem conditioned.test (Λ : Finset Site) (hF : Gap.Report.Test F A) :
    Gap.Report.Test (fun σ => ∫ τ, F τ ∂(conditioned β S hS y Λ σ).toMeasure) A := by
  have hm := hF.1.stronglyMeasurable.integral_kernel (κ := conditioned.kernel β S hS y Λ)
  exact ⟨hm.measurable, fun σ => hF.mean _⟩

theorem conditioned.integral_fill (Λ : Finset Site) (hF : Measurable F)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    (∫ τ, F τ ∂(conditioned β S hS y Λ (fillRegion Λ σ η)).toMeasure) =
      ∫ τ, F τ ∂(conditioned β S hS y Λ σ).toMeasure := by
  have hl := measurable_likelihood hS y
  rw [conditioned.integral, conditioned.integral, gibbsAverage_fill
    (X := fun τ => F τ * Posterior.likelihood S y τ) (hF.mul hl),
    gibbsAverage_fill hl]

theorem conditioned.updates (hu : Updates β Λ ν) (hF : Gap.Report.Test F A) :
    (∫ σ, ∫ τ, F τ ∂(conditioned β S hS y Λ σ).toMeasure
        ∂Heat.post ν.toMeasure (table S) 1 y) =
      ∫ τ, F τ ∂Heat.post ν.toMeasure (table S) 1 y := by
  let L := Posterior.likelihood S y
  let G := fun σ => ∫ τ, F τ ∂(conditioned β S hS y Λ σ).toMeasure
  have hl := likelihood_bounded S hS y
  have hf : IsBoundedObservable F := ⟨hF.1, A, hF.2⟩
  have ht := conditioned.test (β := β) S hS y Λ hF
  have hg : IsBoundedObservable G := ⟨ht.1, A, ht.2⟩
  have he (σ) : gibbsAverage β Λ (fun τ => G τ * L τ) σ =
      gibbsAverage β Λ (fun τ => F τ * L τ) σ := by
    have hc : gibbsAverage β Λ (fun τ => G τ * L τ) σ = G σ * gibbsAverage β Λ L σ := by
      have hf' (η) : G (fillRegion Λ σ η) = G σ := conditioned.integral_fill S hS y Λ hF.1 σ η
      simp only [gibbsAverage_finite (hg.mul hl).1, gibbsAverage_finite hl.1,
        ← integral_patternLaw, hf', integral_const_mul, L]
    rw [hc]
    have hp : 0 < gibbsAverage β Λ L σ := evidence_pos _ hS y
    exact congrArg (· * gibbsAverage β Λ L σ) (conditioned.integral S hS y Λ σ F) |>.trans
      (div_mul_cancel₀ _ hp.ne')
  rw [← posterior_eq_integral ν hS y, ← posterior_eq_integral ν hS y]
  unfold Posterior.posterior
  apply congrArg (· / _)
  exact (hu.integral ((hg.mul hl).integrable ν)).trans ((integral_congr_ae
    (.of_forall he)).trans (hu.integral ((hf.mul hl).integrable ν)).symm)

theorem conditioned.tower (h : Λ' ⊆ Λ) (σ : SpinConfiguration 2)
    (hF : Gap.Report.Test F A) :
    (∫ τ, ∫ ξ, F ξ ∂(conditioned β S hS y Λ' τ).toMeasure
        ∂(conditioned β S hS y Λ σ).toMeasure) =
      ∫ ξ, F ξ ∂(conditioned β S hS y Λ σ).toMeasure :=
  conditioned.updates S hS y (LayerBridge.Exterior.updates_kernel β h σ) hF

theorem conditioned.gibbs (hν : IsGibbsState β ν) (Λ : Finset Site)
    (hF : Gap.Report.Test F A) :
    (∫ σ, ∫ τ, F τ ∂(conditioned β S hS y Λ σ).toMeasure
        ∂Heat.post ν.toMeasure (table S) 1 y) =
      ∫ τ, F τ ∂Heat.post ν.toMeasure (table S) 1 y :=
  conditioned.updates S hS y (ν := ν) (Λ := Λ)
    ((gibbs_iff_specification β ν).mp hν Λ) hF

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior
end
