module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Signal

/-! Integration of a continuous family of signals commutes with centering
and with prediction at every history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Record (fresh law mean_eq_integral integrable_continuous)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}
  {w F G : Table T R N}
variable {Z : Type} [MetricSpace Z] [CompactSpace Z]
  {f : Z → Spin N → ℝ}

private theorem continuous_param {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] {A : X → Spin N} (hA : Continuous A)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z => ∫ y, f z (A y) ∂μ) := by
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun z y => f z (A y))
    (hf.comp (continuous_fst.prodMk (hA.comp continuous_snd))) isCompact_univ

theorem continuous_prediction (hab : a ≠ b) (hH : Continuous H) (P : Plan T R)
    (j : Fin R) (e : T → Vertex T) (hf : Continuous (Function.uncurry f))
    (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    Continuous (fun z => prediction hab H P j e (f z) i ω σ) := by
  let S := pre hab H P ω (P.atSite j i) σ
  have := isProbabilityMeasure_tilted (integrable_continuous (μ := fresh (Vertex T) N)
    (Record.continuous_section hab hH S σ).rexp)
  have hu := (continuous_apply (e i)).comp
    ((Record.continuous_graft hab S).comp (Continuous.prodMk_right σ))
  simp only [prediction, Record.look_eq_tilted]
  exact continuous_param _ hu hf

theorem continuous_deviation (hab : a ≠ b) (hH : Continuous H) (P : Plan T R)
    (j : Fin R) (e : T → Vertex T) (hf : Continuous (Function.uncurry f))
    (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    Continuous (fun z => deviation hab H P j e (f z) i ω σ) := by
  have := Record.law_probability hH
  simp only [deviation, mean_eq_integral]
  exact (continuous_prediction hab hH P j e hf i ω σ).sub
    (continuous_param _ (continuous_apply (e i)) hf)

variable [MeasurableSpace Z] [SecondCountableTopology Z] [OpensMeasurableSpace Z]

theorem deviation_mixture (hab : a ≠ b) (hH : Continuous H) (P : Plan T R)
    (j : Fin R) (e : T → Vertex T) (hf : Continuous (Function.uncurry f))
    (ν : Measure Z) [IsProbabilityMeasure ν] (i : T) (ω : Tape T R)
    (σ : Vertex T → Spin N) :
    deviation hab H P j e (fun v => ∫ z, f z v ∂ν) i ω σ =
      ∫ z, deviation hab H P j e (f z) i ω σ ∂ν := by
  have := Record.law_probability hH
  let S := pre hab H P ω (P.atSite j i) σ
  have := isProbabilityMeasure_tilted (integrable_continuous (μ := fresh (Vertex T) N)
    (Record.continuous_section hab hH S σ).rexp)
  have hu := (continuous_apply (e i)).comp
    ((Record.continuous_graft hab S).comp (Continuous.prodMk_right σ))
  have h1 := integrable_continuous (μ := ν)
    (continuous_prediction hab hH P j e hf i ω σ)
  have h2 := integrable_continuous (μ := ν)
    (continuous_param (law H) (continuous_apply (e i)) hf)
  simp only [deviation, mean_eq_integral]
  rw [integral_sub h1 h2]
  simp only [prediction, Record.look_eq_tilted]
  exact congrArg₂ (· - ·)
    (integral_integral_swap (f := fun z (q : (Vertex T → Spin N) × (Vertex T → Circle)) =>
      f z (graft hab S σ q.1 q.2 (e i)))
      (integrable_continuous (hf.comp (continuous_fst.prodMk (hu.comp continuous_snd))))).symm
    (integral_integral_swap (f := fun z (τ : Vertex T → Spin N) => f z (τ (e i)))
      (integrable_continuous (hf.comp
        (continuous_fst.prodMk ((continuous_apply (e i)).comp continuous_snd))))).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
