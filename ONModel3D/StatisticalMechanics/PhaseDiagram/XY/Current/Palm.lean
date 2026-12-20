module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Algebra.Group.Equiv.Basic

/-! Mass transport and the measure on roots at the origin. An index can
describe a direction and a copy number. Its event specifies exactly when
that index is an outgoing arrow. We keep the measure unnormalised. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm

open Filter MeasureTheory
open scoped ENNReal

variable {Ω I G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If the origin sends `F z ω` to `z`, then `z` sends `F (-z) (τ z ω)` back.
Expected sent and received mass agree, including when both are infinite. -/
theorem mass_transport [AddGroup G] [Countable G] {τ : G → Ω → Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ) {F : G → Ω → ℝ≥0∞}
    (hF : ∀ z, Measurable (F z)) :
    (∫⁻ ω, ∑' z, F z ω ∂μ) = ∫⁻ ω, ∑' z, F (-z) (τ z ω) ∂μ := by
  rw [lintegral_tsum (fun z => (hF z).aemeasurable),
    lintegral_tsum (f := fun z ω => F (-z) (τ z ω))
      (fun z => ((hF (-z)).comp (hτ z).measurable).aemeasurable)]
  rw [← (Equiv.neg G).tsum_eq (fun z => ∫⁻ ω, F z ω ∂μ)]
  exact tsum_congr fun z => ((hτ z).lintegral_comp (hF (-z))).symm

variable [MeasurableSpace I] {A : I → Set Ω}

/-- Count every available root once, then average over configurations. -/
def measure (μ : Measure Ω) (A : I → Set Ω) : Measure (Ω × I) :=
  Measure.sum fun i => (μ.restrict (A i)).map (fun ω => (ω,i))

theorem measure_univ (μ : Measure Ω) (A : I → Set Ω) :
    measure μ A Set.univ = ∑' i, μ (A i) := by
  simp only [measure,Measure.sum_apply _ MeasurableSet.univ,
    Measure.map_apply measurable_prodMk_right MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ]

theorem finite (h : (∑' i, μ (A i)) < ∞) : IsFiniteMeasure (measure μ A) :=
  ⟨by rwa [measure_univ]⟩

variable [Countable I]

/-- Integration under the root measure is expectation of a sum over available roots. -/
theorem lintegral_measure (hA : ∀ i, MeasurableSet (A i))
    {F : Ω × I → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂measure μ A) =
      ∫⁻ ω, ∑' i, (A i).indicator (fun z => F (z,i)) ω ∂μ := by
  rw [measure,lintegral_sum_measure,
    lintegral_tsum (f := fun i => (A i).indicator (fun z => F (z,i)))
      (fun i => ((hF.comp measurable_prodMk_right).indicator (hA i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [lintegral_map hF measurable_prodMk_right,lintegral_indicator (hA i)]

variable [MeasurableSingletonClass I]

/-- A full-measure rooted property holds simultaneously for every root at
the origin of almost every sample. No measurability of the property is needed. -/
theorem ae_measure_iff (hA : ∀ i, MeasurableSet (A i)) {P : Ω × I → Prop} :
    (∀ᵐ x ∂measure μ A, P x) ↔ ∀ᵐ ω ∂μ, ∀ i, ω ∈ A i → P (ω,i) := by
  rw [measure,Measure.ae_sum_iff,ae_all_iff]
  refine forall_congr' fun i => ?_
  rw [(measurableEmbedding_prod_mk_right i).ae_map_iff,ae_restrict_iff' (hA i)]

/-- The same assertion for every translate of almost every sample. -/
theorem ae_all_roots [Countable G] {τ : G → Ω → Ω} (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hA : ∀ i, MeasurableSet (A i)) {P : Ω × I → Prop} (hP : ∀ᵐ x ∂measure μ A, P x) :
    ∀ᵐ ω ∂μ, ∀ z i, τ z ω ∈ A i → P (τ z ω,i) :=
  ae_all_iff.mpr fun z => (hτ z).quasiMeasurePreserving.ae ((ae_measure_iff hA).mp hP)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm
end
