module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Kernel
import ONModel3D.StatisticalMechanics.CenterPlane.Projection

/-! Source-to-wall replacement for events. Equality on the intermediate
spins is enough even when an event also uses auxiliary randomness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.CenterPlane
open scoped ENNReal

namespace Pair

variable (p : Pair)

/-- Density of the physical source pairing, before both projections. -/
def source (σ : SpinConfiguration 2) : ℝ := p.X σ * p.Y σ

/-- Density of the two wall projections, without the geometric prefactor. -/
def product (σ : SpinConfiguration 2) : ℝ := p.front σ * p.back σ

theorem source_nonneg (σ : SpinConfiguration 2) : 0 ≤ p.source σ :=
  mul_nonneg (p.near_nonneg σ) (p.far_nonneg σ)

theorem product_nonneg (σ : SpinConfiguration 2) : 0 ≤ p.product σ :=
  mul_nonneg (p.front_nonneg σ) (p.back_nonneg σ)

theorem source_measurable : Measurable p.source := (p.X * p.Y).continuous.measurable

theorem product_measurable : Measurable p.product :=
  p.front.continuous.measurable.mul p.back_measurable

theorem product_integrable : Integrable p.product vacuum :=
  p.back_integrable.bdd_mul p.front.continuous.aestronglyMeasurable
    (.of_forall p.front.norm_coe_le_norm)

theorem agree : AgreesOn
    (vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ)))
    (vacuum.withDensity (fun σ => ENNReal.ofReal (p.product σ))) p.region := by
  intro H hd
  rw [integral_withDensity_eq_integral_toReal_smul₀
    p.source_measurable.ennreal_ofReal.aemeasurable (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀
    p.product_measurable.ennreal_ofReal.aemeasurable (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.source_nonneg _),
    ENNReal.toReal_ofReal (p.product_nonneg _), smul_eq_mul]
  exact p.middle hd

theorem replace {H : SpinConfiguration 2 → ℝ≥0∞} (hm : Measurable H) (hd : DependsOn H p.region) :
    (∫⁻ σ, ENNReal.ofReal (p.source σ) * H σ ∂vacuum) =
      ∫⁻ σ, ENNReal.ofReal (p.product σ) * H σ ∂vacuum := by
  have hs : IsFiniteMeasure (vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) :=
    isFiniteMeasure_withDensity_ofReal (integrable (p.X * p.Y)).hasFiniteIntegral
  have ht : IsFiniteMeasure (vacuum.withDensity (fun σ => ENNReal.ofReal (p.product σ))) :=
    isFiniteMeasure_withDensity_ofReal p.product_integrable.hasFiniteIntegral
  have hu := observed_le 2 p.region
  have he : (vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))).trim hu =
      (vacuum.withDensity (fun σ => ENNReal.ofReal (p.product σ))).trim hu := by
    apply @Measure.ext _ (observed 2 p.region)
    intro E hE
    rw [trim_measurableSet_eq hu hE, trim_measurableSet_eq hu hE]
    exact measure_eq_of_agreesOn p.agree hE
  have h := congrArg (fun μ : @Measure _ (observed 2 p.region) =>
    @lintegral _ (observed 2 p.region) μ H) he
  rw [lintegral_trim hu (measurable_observed hm hd), lintegral_trim hu (measurable_observed hm hd),
    lintegral_withDensity_eq_lintegral_mul _ p.source_measurable.ennreal_ofReal hm,
    lintegral_withDensity_eq_lintegral_mul _ p.product_measurable.ennreal_ofReal hm] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {spin : Ω → SpinConfiguration 2}
    {P : ProbabilityMeasure Ω} {κ : Kernel (SpinConfiguration 2) Ω}

/-- Evaluate the original charge experiment before projecting either leg. -/
def original (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω) : Measure Ω :=
  P.toMeasure.withDensity (ENNReal.ofReal ∘ p.source ∘ spin)

theorem original_finite (hs : Measurable spin) (P : ProbabilityMeasure Ω) :
    IsFiniteMeasure (p.original spin P) := by
  have hi : Integrable (p.source ∘ spin) P.toMeasure :=
    (integrable_map_measure p.source_measurable.aestronglyMeasurable hs.aemeasurable).mp
      ((p.X * p.Y).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

/-- Conditional on the full spins only the probability of the event needs
to be local. There is no independence assumption on the two endpoints. -/
theorem event (hs : Measurable spin) (hp : P.toMeasure = vacuum.bind κ)
    (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ) {E : Set Ω} (hE : MeasurableSet E)
    (hd : DependsOn (fun σ => κ σ E) p.region) :
    p.original spin P E = (P.toMeasure.withDensity (ENNReal.ofReal ∘ p.product ∘ spin)) E := by
  exact (kernel_weight hs hp hr p.source_measurable.ennreal_ofReal hE).trans <|
    (p.replace (κ.measurable_coe hE) hd).trans
      (kernel_weight hs hp hr p.product_measurable.ennreal_ofReal hE).symm

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
