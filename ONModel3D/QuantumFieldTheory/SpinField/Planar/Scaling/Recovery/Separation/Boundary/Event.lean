module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Limit
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Order.Filter.IndicatorFunction

/-! The shared-record assertion also gives an equality of sigma
algebras after adjoining the ambient null sets to each record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Filter MeasureTheory

variable {Ω : Type*} {U V J : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ρ : Measure Ω} {s : Set Ω}

private theorem event_iff :
    MeasurableSet[eventuallyMeasurableSpace J (ae ρ)] s ↔
      AEStronglyMeasurable[J] (s.indicator (fun _ => (1:ℝ))) ρ := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨t.indicator (fun _ => (1:ℝ)),stronglyMeasurable_const.indicator ht,
      (indicator_const_eventuallyEq one_ne_zero).mpr he⟩
  rintro ⟨f,hf,he⟩
  refine ⟨f ⁻¹' {1},hf.measurable (measurableSet_singleton _),?_⟩
  filter_upwards [he] with x hx
  change x ∈ s ↔ f x = 1
  rw [← hx]
  by_cases h : x ∈ s <;> simp [h]

variable [IsProbabilityMeasure ρ]

private theorem indicator_memLp (hj : J ≤ m)
    (hs : MeasurableSet[eventuallyMeasurableSpace J (ae ρ)] s) :
    MemLp (s.indicator (fun _ => (1:ℝ))) 2 ρ := by
  obtain ⟨t,ht,he⟩ := hs
  exact (memLp_const _).indicator (show NullMeasurableSet s ρ from ⟨t,hj t ht,he⟩)

theorem Markov.intersection (h : Markov ρ U V J) (hu : U ≤ m) :
    eventuallyMeasurableSpace J (ae ρ) =
      eventuallyMeasurableSpace U (ae ρ) ⊓ eventuallyMeasurableSpace V (ae ρ) := by
  refine le_antisymm (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨h₁,h₂⟩ := (h.shared _ (indicator_memLp h.le hs)).mp (event_iff.mp hs)
    exact ⟨event_iff.mpr h₁,event_iff.mpr h₂⟩
  exact event_iff.mpr ((h.shared _ (indicator_memLp hu hs.1)).mpr
    ⟨event_iff.mp hs.1,event_iff.mp hs.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
