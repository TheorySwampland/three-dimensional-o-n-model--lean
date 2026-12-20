module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkFlip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Flip

/-! The unnormalised Palm mass is unchanged by the random reversals. The
flipped network and the original one both have two-sided averages. If
the infinite lines of the flipped network agree, then every original
infinite line on the multiple-line event has average zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped ENNReal

variable {β : ℝ}

theorem flippedLaw_reference (hβ : 0 ≤ β) (i : Index) :
    (flippedLaw hβ).toMeasure (reference i) = (networkLaw hβ).toMeasure (reference i) := by
  have h₁ : MeasurePreserving (fun z : Network × (Address → Bool) => flipNetwork z.1 z.2)
      ((networkLaw hβ).toMeasure.prod coinLaw) (flippedLaw hβ).toMeasure :=
    ⟨measurable_flipNetwork,(flippedLaw_eq hβ).symm⟩
  have h₂ : MeasurePreserving Prod.fst ((networkLaw hβ).toMeasure.prod coinLaw)
      (networkLaw hβ).toMeasure := measurePreserving_fst
  rw [← h₁.measure_preimage (measurableSet_reference i).nullMeasurableSet,
    ← h₂.measure_preimage (measurableSet_reference i).nullMeasurableSet]
  rfl

theorem flippedLaw_outgoing_mass (hβ : 0 ≤ β) :
    (∑' i, (flippedLaw hβ).toMeasure (outgoing i)) =
      ∑' i, (networkLaw hβ).toMeasure (outgoing i) := by
  rw [outgoing_mass (flippedLaw_stationary hβ),outgoing_mass (networkLaw_stationary hβ)]
  exact tsum_congr (flippedLaw_reference hβ)

theorem flippedLaw_outgoing_finite (hβ : 0 ≤ β) :
    (∑' i, (flippedLaw hβ).toMeasure (outgoing i)) < ∞ :=
  (flippedLaw_outgoing_mass hβ).trans_lt (networkLaw_outgoing_finite hβ)

theorem flippedLaw_allOrbitAverages (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(flippedLaw hβ).toMeasure, AllOrbitAverages ω :=
  ae_allOrbitAverages (flippedLaw_stationary hβ) (flippedLaw_valid hβ)
    (flippedLaw_outgoing_finite hβ)

/-- Apply the deterministic splicing conclusion once the averaging event
is known to survive all admissible finite replacements. -/
theorem flippedLaw_common_of_replacements (hβ : 0 ≤ β)
    (hjoin : ∀ ω, Admissible ω → ∀ p q, InfiniteOrbit ω p → InfiniteOrbit ω q →
      ¬SameOrbit ω p q → ∃ ω' w, IsReplacement ω ω' ∧ JoinsTails ω p q ω' w)
    (hchange : ∀ᵐ ω ∂(flippedLaw hβ).toMeasure, ∀ ω',
      IsReplacement ω ω' → AllOrbitAverages ω') :
    ∀ᵐ ω ∂(flippedLaw hβ).toMeasure, CommonInfiniteAverage ω := by
  filter_upwards [flippedLaw_admissible hβ,hchange] with ω hv ha
  apply commonInfiniteAverage_of_joins
  intro p q hp hq hpq
  obtain ⟨ω',w,hr,hw⟩ := hjoin ω hv p q hp hq hpq
  exact ⟨ω',w,hw,ha ω' hr⟩

theorem networkLaw_multiple_orbitAverage_zero (hβ : 0 ≤ β)
    (hc : ∀ᵐ ω ∂(flippedLaw hβ).toMeasure, CommonInfiniteAverage ω) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, MultipleInfinite ω →
      ∀ p, InfiniteOrbit ω p → HasOrbitAverage ω p 0 := by
  rw [flippedLaw_eq] at hc
  have hp : ∀ᵐ z ∂(networkLaw hβ).toMeasure.prod coinLaw,
      CommonInfiniteAverage (flipNetwork z.1 z.2) :=
    ae_of_ae_map measurable_flipNetwork.aemeasurable hc
  filter_upwards [networkLaw_valid hβ,networkLaw_allOrbitAverages hβ,
    Measure.ae_ae_of_ae_prod hp] with ω hv ha hω
  exact allOrbitAverages_zero_of_choices hv ha coinLaw_pair hω

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
