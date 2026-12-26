module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Measurable
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Marginal
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Boundary

/-! Integrating the conditional area estimate over the Gaussian readings.
This step is made in the reference law before the entropy comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Replica Set
open Split (Box base base_weight)
open Linear (replica)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E]
  {b σ : ℝ} {d : ι → ℝ} {T : Stack κ ι → Stack κ ι}

theorem Moment.of_box {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {p U : (ι → ℝ) → ℝ} (hp : Transport.HasDensity (Icc 0 d) p μ)
    (hU : ContinuousOn U (Icc 0 d)) :
    Moment μ U (Real.log (∫ x, Real.exp (U x) ∂μ)) :=
  .log (Heat.integrable_on_box hp (Real.continuous_exp.comp_continuousOn hU))

theorem Moment.comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {U : Y → ℝ} {B : ℝ}
    (h : Moment ν U B) (hf : MeasurePreserving f μ ν) : Moment μ (U ∘ f) B := by
  rw [← hf.map_eq] at h
  refine ⟨h.measurable.comp_measurable hf.measurable, ?_⟩
  have h1 := h.bound
  rwa [lintegral_map' h.measurable.exp.ennreal_ofReal hf.measurable.aemeasurable] at h1

variable [DecidableEq κ] [DecidableEq ι]

theorem Motion.lintegral_test (hT : Motion T) (u v : E → ι) (J : E → ℝ)
    (hb : 0 < b) (hd : Box d) (γ : κ → Bool) (hσ : 0 < σ)
    {U : (ι → ℝ) → ℝ} (hU : Measurable U) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (test u v J b d γ σ T U ω))
      ∂law (Split.law d (base u v J d)) γ σ) ≤
    ∫⁻ ω, ENNReal.ofReal (Real.exp (U (replica ω.1 none)))
      ∂law (Split.law d (base u v J d)) γ σ := by
  have := (base_weight u v J d).prob hd
  have hm : Measurable fun ω : Sample κ ι => U (replica ω.1 none) :=
    hU.comp ((measurable_replica none).comp measurable_fst)
  rw [lintegral_law γ hσ (hT.measurable_test u v J hb d γ σ hU).exp.ennreal_ofReal,
    lintegral_law γ hσ hm.exp.ennreal_ofReal]
  exact lintegral_mono fun A => hT.conditional u v J hb hd γ hσ A U

theorem Motion.moment (hT : Motion T) (u v : E → ι) (J : E → ℝ)
    (hb : 0 < b) (hd : Box d) (γ : κ → Bool) (hσ : 0 < σ)
    {U : (ι → ℝ) → ℝ} {B : ℝ} (hU : Measurable U)
    (hB : Moment (Split.law d (base u v J d)) U B) :
    Moment (law (Split.law d (base u v J d)) γ σ) (test u v J b d γ σ T U) B := by
  have := (base_weight u v J d).prob hd
  have hm : MeasurePreserving (fun ω : Sample κ ι => replica ω.1 none)
      (law (Split.law d (base u v J d)) γ σ) (Split.law d (base u v J d)) :=
    ⟨(measurable_replica _).comp measurable_fst, map_replica _ γ hσ none⟩
  exact ⟨(hT.measurable_test u v J hb d γ σ hU).aemeasurable,
    (hT.lintegral_test u v J hb hd γ hσ hU).trans (hB.comp hm).bound⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
