module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.State
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Stationary

/-! The law with positive exterior signs depends measurably on the bond
strengths and the site fields, continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology ENNReal
open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)

variable {A : Type*} [MeasurableSpace A] {J : A → LatticeBond → ℝ} {g : A → Site → ℝ}
  {F : (Site → Bool) → ℝ}

theorem measurable_chance (hJm : ∀ e, Measurable fun a => J a e)
    (hgm : ∀ x, Measurable fun a => g a x) (Λ : Finset Site) (τ : Site → Bool) (b : ↥Λ → Bool) :
    Measurable fun a => chance Λ (J a) (g a) τ b := by
  have he (b : ↥Λ → Bool) : Measurable fun a => Real.exp (energy Λ (J a) (g a) (merge τ b)) := by
    refine Real.measurable_exp.comp (Measurable.add ?_ ?_)
    · exact Finset.measurable_sum _ fun e _ => (hJm e).mul_const _
    · exact Finset.measurable_sum _ fun x _ => (hgm x).mul_const _
  exact (he b).div (Finset.measurable_sum _ fun b _ => he b)

theorem measurable_plus (hJm : ∀ e, Measurable fun a => J a e)
    (hgm : ∀ x, Measurable fun a => g a x) (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    Measurable fun a => plus Λ (J a) (g a) F :=
  Finset.measurable_sum _ fun b _ => (measurable_chance hJm hgm Λ _ b).const_mul _

theorem measurable_integral_state (hJ : ∀ a e, 0 ≤ J a e)
    (hJm : ∀ e, Measurable fun a => J a e) (hgm : ∀ x, Measurable fun a => g a x)
    (hF : Continuous F) : Measurable fun a => ∫ ω, F ω ∂(state (J a) (g a)).toMeasure :=
  measurable_of_tendsto_metrizable (fun n => measurable_plus hJm hgm (box n) F)
    (tendsto_pi_nhds.mpr fun a => (tendsto_plus (hJ a) (g a) hF).comp tendsto_box)

theorem measurable_state (hJ : ∀ a e, 0 ≤ J a e) (hJm : ∀ e, Measurable fun a => J a e)
    (hgm : ∀ x, Measurable fun a => g a x) :
    Measurable fun a => (state (J a) (g a)).toMeasure := by
  refine .measure_of_isPiSystem_of_isProbabilityMeasure generate_positiveOn
    isPiSystem_positiveOn ?_
  rintro _ ⟨S, rfl⟩
  have h : (fun a => (state (J a) (g a)).toMeasure (positiveOn S)) =
      fun a => ENNReal.ofReal (∫ ω, positiveTest S ω ∂(state (J a) (g a)).toMeasure) := by
    funext a
    change _ = ENNReal.ofReal (∫ ω, (positiveOn S).indicator 1 ω ∂_)
    rw [integral_indicator_one (isClopen_positiveOn S).isClosed.measurableSet,
      ofReal_measureReal]
  rw [h]
  exact (measurable_integral_state hJ hJm hgm (positiveTest S).continuous).ennreal_ofReal

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
