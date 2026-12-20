module

public import ONModel3D.StatisticalMechanics.CenterKernel.Plan
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Expected total prediction cost under any coupling of the strip
marginals, center-kernel/latent.md, lines 48–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

variable {N : ℕ+} {S : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {π : ProbabilityMeasure (Pattern N S × Pattern N S)}

private theorem integrable_eval {X : Type*} [MeasurableSpace X] (ρ : ProbabilityMeasure X)
    {F : SpinConfiguration N → ℝ} (hf : Measurable F) (hb : ∀ σ, |F σ| ≤ 4)
    {g : X → SpinConfiguration N} (hg : Measurable g) :
    Integrable (fun x => F (g x)) ρ.toMeasure :=
  Integrable.of_bound (hf.comp hg).aestronglyMeasurable 4
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb (g x)))

theorem integrable_pair (π : ProbabilityMeasure (Pattern N S × Pattern N S))
    (ω : SpinConfiguration N) {F : SpinConfiguration N → ℝ} (hf : Measurable F)
    (hb : ∀ σ, |F σ| ≤ 4) :
    Integrable (fun z => F (fillRegion S ω z.1) + F (fillRegion S ω z.2)) π.toMeasure := by
  have hc := (continuous_fill S ω).measurable
  exact (integrable_eval π hf hb (hc.comp measurable_fst)).add
    (integrable_eval π hf hb (hc.comp measurable_snd))

theorem Plan.integral_add (hπ : Plan S μ ν π) (ω : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Measurable F) (hd : DependsOn F (S : Set Site))
    (hb : ∀ σ, |F σ| ≤ 4) :
    (∫ z, F (fillRegion S ω z.1) + F (fillRegion S ω z.2) ∂π.toMeasure) =
      ∫ σ, F σ ∂mass μ ν := by
  have hc := (continuous_fill S ω).measurable
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) : Integrable F ρ.toMeasure :=
    integrable_eval ρ hf hb measurable_id
  rw [mass, integral_add_measure (hi μ) (hi ν), ← hπ.integral_left ω hf hd,
    ← hπ.integral_right ω hf hd]
  exact MeasureTheory.integral_add (integrable_eval π hf hb (hc.comp measurable_fst))
    (integrable_eval π hf hb (hc.comp measurable_snd))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
