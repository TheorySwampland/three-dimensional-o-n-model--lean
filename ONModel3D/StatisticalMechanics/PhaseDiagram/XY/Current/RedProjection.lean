module

public import Mathlib.Dynamics.Ergodic.RadonNikodym

/-! Project a translation-invariant event onto one colour of a joint law.
Its density with respect to the marginal lies between zero and one and
is almost everywhere invariant. The ambient system need not be ergodic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {r : Ω → X} {s : Set Ω} {f : Ω → Ω} {g : X → X}

theorem restrict_map_preserving (hf : MeasurePreserving f μ μ)
    (hg : Measurable g) (hr : Measurable r) (hc : g ∘ r =ᵐ[μ] r ∘ f)
    (hs : MeasurableSet s) (hi : f ⁻¹' s =ᵐ[μ] s) :
    MeasurePreserving g ((μ.restrict s).map r) ((μ.restrict s).map r) := by
  have h := hf.restrict_preimage hs
  rw [Measure.restrict_congr_set hi] at h
  refine ⟨hg,?_⟩
  rw [Measure.map_map hg hr,Measure.map_congr (ae_restrict_of_ae hc),
    ← Measure.map_map hr hf.measurable,h.map_eq]

theorem restrict_map_le (hr : MeasurePreserving r μ ν) (s : Set Ω) :
    (μ.restrict s).map r ≤ ν :=
  (Measure.map_mono Measure.restrict_le_self hr.measurable).trans_eq hr.map_eq

theorem restrict_map_ac (hr : MeasurePreserving r μ ν) (s : Set Ω) :
    (μ.restrict s).map r ≪ ν :=
  Measure.absolutelyContinuous_of_le (restrict_map_le hr s)

def eventDensity (μ : Measure Ω) (s : Set Ω) (r : Ω → X) (ν : Measure X) (x : X) : ℝ :=
  (((μ.restrict s).map r).rnDeriv ν x).toReal

theorem measurable_eventDensity (μ : Measure Ω) (s : Set Ω) (r : Ω → X) (ν : Measure X) :
    Measurable (eventDensity μ s r ν) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem eventDensity_nonneg (μ : Measure Ω) (s : Set Ω) (r : Ω → X) (ν : Measure X) (x : X) :
    0 ≤ eventDensity μ s r ν x := ENNReal.toReal_nonneg

theorem eventDensity_le_one [IsFiniteMeasure ν] (hr : MeasurePreserving r μ ν) (s : Set Ω) :
    ∀ᵐ x ∂ν, eventDensity μ s r ν x ≤ 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (restrict_map_le hr s)] with x hx
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem eventDensity_invariant (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g ν ν)
    (hr : Measurable r) (hc : g ∘ r =ᵐ[μ] r ∘ f)
    (hs : MeasurableSet s) (hi : f ⁻¹' s =ᵐ[μ] s) :
    eventDensity μ s r ν ∘ g =ᵐ[ν] eventDensity μ s r ν := by
  have h := restrict_map_preserving hf hg.measurable hr hc hs hi
  filter_upwards [h.rnDeriv_comp_aeEq hg] with x hx
  exact congrArg ENNReal.toReal hx

theorem integral_eventDensity_mul (hr : MeasurePreserving r μ ν) (s : Set Ω)
    {F : X → ℝ} (hF : Measurable F) :
    (∫ x, eventDensity μ s r ν x * F x ∂ν) = ∫ ω in s, F (r ω) ∂μ := by
  unfold eventDensity
  rw [integral_toReal_rnDeriv_mul (restrict_map_ac hr s),
    integral_map hr.measurable.aemeasurable hF.aestronglyMeasurable]

theorem integral_eventDensity (hr : MeasurePreserving r μ ν) (s : Set Ω) :
    (∫ x, eventDensity μ s r ν x ∂ν) = μ.real s := by
  unfold eventDensity
  rw [Measure.integral_toReal_rnDeriv (restrict_map_ac hr s),
    map_measureReal_apply hr.measurable MeasurableSet.univ,
    Set.preimage_univ,measureReal_restrict_apply_univ]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
