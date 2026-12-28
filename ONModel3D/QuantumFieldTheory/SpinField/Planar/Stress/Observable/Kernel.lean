module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
public import ONModel3D.StatisticalMechanics.Window
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A finite Gibbs update smooths local observations

The normalized update kernel is strictly positive and jointly continuous
on the compact product of exterior configurations and interior patterns.
A probe supported inside the update region needs only integrability for
the product law there. The resulting observation is continuous.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory

variable {Λ : Finset Site} {X : Observable}

theorem continuous_criticalDensity (Λ : Finset Site) :
    Continuous (conditionalDensity (N := 2) betaChi Λ).uncurry :=
  (continuous_conditionalDensity 2 Λ).comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

theorem conditionalDensity_dependsOn (Λ : Finset Site) (η : Pattern 2 Λ) :
    DependsOn (fun σ => conditionalDensity betaChi Λ σ η) (neighborhood Λ : Set Site) := by
  intro σ τ e
  have he := weight_eq_of_neighborhood (Λ := Λ) (σ := σ) (τ := τ) (fun x hx => e x hx) betaChi
  simp only [conditionalDensity, he]

theorem gibbsAverage_density (hX : Measurable X) (hx : DependsOn X (Λ : Set Site))
    (σ : SpinConfiguration 2) :
    gibbsAverage Λ X σ =
      ∫ η, X (fillRegion Λ (exterior 0) η) * conditionalDensity betaChi Λ σ η ∂reference 2 Λ := by
  have he (η : Pattern 2 Λ) :
      X (fillRegion Λ σ η) = X (fillRegion Λ (exterior 0) η) := by
    apply hx
    intro x hx'
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx')]
  simp only [gibbsAverage_finite hX, finiteExpectation, he, conditionalDensity,
    ← mul_div_assoc, integral_div, reference]

theorem continuous_integral_kernel {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [FirstCountableTopology A] [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {μ : Measure B} {f : B → ℝ} (hf : Integrable f μ)
    {p : A → B → ℝ} (hp : Continuous p.uncurry) :
    Continuous (fun a => ∫ b, f b * p a b ∂μ) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  have h1 (a : A) : Continuous (p a) :=
    hp.comp ((continuous_const (y := a)).prodMk continuous_id)
  have h2 (b : B) : Continuous (fun a => p a b) :=
    hp.comp (continuous_id.prodMk (continuous_const (y := b)))
  refine continuous_of_dominated (bound := fun b => ‖f b‖ * K)
    (fun a => hf.aestronglyMeasurable.mul (h1 a).aestronglyMeasurable)
    (fun a => ae_of_all _ fun b => ?_) (hf.norm.mul_const K)
    (ae_of_all _ fun b => continuous_const.mul (h2 b))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK (a, b) (Set.mem_univ _)) (norm_nonneg _)

theorem continuous_gibbsAverage_of_integrable (hX : Measurable X)
    (hx : DependsOn X (Λ : Set Site))
    (hi : Integrable (fun η => X (fillRegion Λ (exterior 0) η)) (reference 2 Λ)) :
    Continuous (gibbsAverage Λ X) := by
  rw [show gibbsAverage Λ X = _ from funext (gibbsAverage_density hX hx)]
  exact continuous_integral_kernel hi (continuous_criticalDensity Λ)

theorem continuous_gibbsAverage (hX : IsBoundedObservable X) (hx : DependsOn X (Λ : Set Site)) :
    Continuous (gibbsAverage Λ X) := by
  obtain ⟨hm, C, hC⟩ := hX
  exact continuous_gibbsAverage_of_integrable hm hx
    (Integrable.of_bound (hm.comp (continuous_fill Λ (exterior 0)).measurable).aestronglyMeasurable
      C (.of_forall fun _ => by simpa only [Real.norm_eq_abs] using hC _))

theorem observe_dependsOn (F : C(Pattern 2 Λ, ℝ)) :
    DependsOn (observe F) (Λ : Set Site) := by
  intro σ τ e
  exact congrArg F (funext fun x => e x.val x.property)

theorem observe_cylinder (F : C(Pattern 2 Λ, ℝ)) : IsCylinderProbe (observe F) := by
  obtain ⟨R, hR⟩ := (eventually_subset_box Λ).exists
  exact ⟨.of_continuous (observe F).continuous, R,
    (observe_dependsOn F).mono (Finset.coe_subset.mpr hR)⟩

theorem exists_observe (hX : Continuous X) (hx : DependsOn X (Λ : Set Site)) :
    ∃ F : C(Pattern 2 Λ, ℝ), (observe F : Observable) = X := by
  refine ⟨⟨_, hX.comp (continuous_fill Λ (exterior 0))⟩, ?_⟩
  funext σ
  apply hx
  intro x hx'
  simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
