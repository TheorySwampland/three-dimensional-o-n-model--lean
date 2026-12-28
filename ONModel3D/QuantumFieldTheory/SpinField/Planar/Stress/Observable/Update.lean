module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar
public import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-!
# Gibbs updates of local scalar probes

The critical specification acts on bounded Borel observables. A finite
update removes all dependence on the old spins in its interior. The only
new variables are the exterior neighbors of the updated sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram (weight_eq_of_neighborhood rotateConfig
  rotatePattern rotate_fill rotate_expectation)

/-- Update the sites of a finite region and average the resulting observation. -/
def gibbsAverage (Λ : Finset Site) (X : Observable) : Observable :=
  fun σ => ∫ τ, X τ ∂(updateLaw betaChi Λ σ).toMeasure

variable {X Y : Observable} {Λ S : Finset Site}

theorem gibbsAverage_finite (hX : Measurable X) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    gibbsAverage Λ X σ =
      finiteExpectation betaChi Λ (fun x => (σ x).val) (fun η => X (fillRegion Λ σ η)) := by
  rw [gibbsAverage, updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill Λ σ).measurable.aemeasurable hX.aestronglyMeasurable, integral_patternLaw]

theorem IsBoundedObservable.gibbsAverage (hX : IsBoundedObservable X) (Λ : Finset Site) :
    IsBoundedObservable (Fixed.gibbsAverage Λ X) := by
  obtain ⟨C, hC⟩ := hX.2
  have hm := StronglyMeasurable.integral_kernel
    (κ := specification 2 betaChi Λ) hX.1.stronglyMeasurable
  refine ⟨hm.measurable, C, fun σ => ?_⟩
  simpa only [Fixed.gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := X) (μ := (updateLaw betaChi Λ σ).toMeasure)
      (C := C) (Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (hC τ))

theorem gibbsAverage_fill (hX : Measurable X) (Λ : Finset Site) (σ : SpinConfiguration 2)
    (η : Pattern 2 Λ) :
    gibbsAverage Λ X (fillRegion Λ σ η) = gibbsAverage Λ X σ := by
  simp only [gibbsAverage_finite hX, finiteExpectation, weight_fill, fill_twice]

theorem gibbsAverage_dependsOn (hX : Measurable X) (hS : DependsOn X (S : Set Site))
    (Λ : Finset Site) :
    DependsOn (gibbsAverage Λ X) (↑((S ∪ neighborhood Λ) \ Λ) : Set Site) := by
  intro σ τ h
  let ρ := fillRegion Λ τ (fun i => σ i.val)
  have he (x : Site) (hx : x ∈ S ∪ neighborhood Λ) : σ x = ρ x := by
    by_cases hi : x ∈ Λ
    · simp [ρ, fillRegion, hi]
    · simpa only [ρ, fillRegion, dite_eq_right hi] using h x (Finset.mem_sdiff.mpr ⟨hx, hi⟩)
  have hn (x : Site) (hx : x ∈ neighborhood Λ) : σ x = ρ x :=
    he x (Finset.mem_union_right _ hx)
  have hf (η : Pattern 2 Λ) : X (fillRegion Λ σ η) = X (fillRegion Λ ρ η) := by
    apply hS
    intro x hx
    by_cases hi : x ∈ Λ
    · simp [fillRegion, hi]
    · simp only [fillRegion, dite_eq_right hi]
      exact he x (Finset.mem_union_left _ hx)
  refine Eq.trans (b := gibbsAverage Λ X ρ) ?_ (gibbsAverage_fill hX Λ τ _)
  simp only [gibbsAverage_finite hX, finiteExpectation, hf, weight_eq_of_neighborhood hn]

theorem IsScalarProbe.gibbsAverage (hX : IsScalarProbe X) (Λ : Finset Site) :
    IsScalarProbe (Fixed.gibbsAverage Λ X) := by
  refine ⟨hX.bounded.gibbsAverage Λ, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hX.supported
    obtain ⟨R, hR⟩ := (eventually_subset_box ((box r ∪ neighborhood Λ) \ Λ)).exists
    exact ⟨R, (gibbsAverage_dependsOn hX.bounded.1 hr Λ).mono (Finset.coe_subset.mpr hR)⟩
  · intro O σ τ h
    have he : τ = rotateConfig O σ := funext fun i => Subtype.ext (h i)
    rw [he, gibbsAverage_finite hX.bounded.1, gibbsAverage_finite hX.bounded.1]
    change finiteExpectation betaChi Λ (O ∘ (fun x => (σ x).val))
      (fun η => X (fillRegion Λ (rotateConfig O σ) η)) = _
    rw [rotate_expectation]
    apply congrArg (finiteExpectation _ _ _)
    funext η
    rw [rotate_fill]
    exact hX.orthogonal O _ _ fun _ => rfl

/-- External insertions survive a Gibbs update exactly. -/
theorem integral_gibbsAverage_mul {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hg : IsGibbsState betaChi ν) (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : ∀ σ η, Y (fillRegion Λ σ η) = Y σ) :
    (∫ σ, gibbsAverage Λ X σ * Y σ ∂ν.toMeasure) = ∫ σ, X σ * Y σ ∂ν.toMeasure := by
  rw [integral_update_of_gibbs hg Λ ((hX.mul hY).integrable ν)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change _ = gibbsAverage Λ (fun τ => X τ * Y τ) σ
  simp only [gibbsAverage_finite hX.1, gibbsAverage_finite (hX.mul hY).1,
    ← integral_patternLaw, he, integral_mul_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
