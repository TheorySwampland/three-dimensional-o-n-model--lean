module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Reject
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Joint

/-! The old marked sample has the tilted marginal. The new sample is its image after replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Five.Angular (Flow)
open Leaf (Side)
open scoped ENNReal

variable [Fintype V] [Fintype E] [DecidableEq E]
variable (G : Graph N V E) (t : E → ℝ) {C K R a b : ℝ}

variable {G t}
namespace Valid
variable (h : Valid G t m Δ C R)
include h

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem half : ∀ e, |t e| ≤ 1 := Lifted.half_field t h.field

omit [DecidableEq E] in
theorem tilted : IsProbabilityMeasure (Tilted.law G t m Δ) :=
  Tilted.probability G h.half h.size h.short

omit [DecidableEq E] in
theorem tilt : Reload.Tilt (G.law m Δ) (Tilted.density G t Δ) (Tilted.gain G (fun e => 2*t e)) :=
  Tilted.tilt G h.field h.size h.short

theorem joint_probability (K : ℝ) : IsProbabilityMeasure (joint G t m Δ C K R) :=
  Reload.joint_probability h.center h.cutoff (plan G t C K R h.size m) h.tilt

theorem probability [DecidableEq V] (K : ℝ) : IsProbabilityMeasure (law G t m Δ C K R) :=
  Reload.law_probability h.center h.cutoff (plan G t C K R h.size m) h.tilt

theorem first (K : ℝ) :
    MeasurePreserving Prod.fst (joint G t m Δ C K R) (Tilted.law G t m Δ) := by
  have hp := Reload.first_preserving G h.center h.cutoff (plan G t C K R h.size m)
  refine ⟨measurable_fst,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_fst hS,joint,Reload.joint,Tilted.law,
    withDensity_apply _ (measurable_fst hS),withDensity_apply _ hS]
  rw [← lintegral_indicator (measurable_fst hS),← lintegral_indicator hS]
  exact hp.lintegral_comp (h.tilt.measurable.ennreal_ofReal.indicator hS)

theorem integrable_count (K : ℝ) : Integrable Reload.count (joint G t m Δ C K R) :=
  Reload.count_integrable h.center h.cutoff (plan G t C K R h.size m) h.tilt

omit h in
theorem out [DecidableEq V] (G : Graph N V E) (t : E → ℝ) (m : ℕ) (Δ C K R : ℝ) :
    MeasurePreserving (Reload.out G) (joint G t m Δ C K R) (law G t m Δ C K R) :=
  Reload.out_preserving G m Δ C R _ _

end Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample
end
