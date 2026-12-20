module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixture
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Recover the entire mixing distribution from a single invariant
magnetization observable. No uniqueness of other Gibbs laws is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {g : SpinConfiguration N → SpinSpace N}

/-- A measurable invariant observable is constant in an ergodic state. -/
theorem invariant_ae_constant {E : Type*} [Nonempty E] [MeasurableSpace E]
    [MeasurableSpace.CountablySeparated E]
    {g : SpinConfiguration N → E} (he : IsErgodicGibbsState β ν) (hg : Measurable g)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) :
    ∃ c, ∀ᵐ σ ∂ν.toMeasure, g σ = c := by
  refine exists_eventuallyEq_const_of_forall_separating (f := g) MeasurableSet ?_
  intro E hE
  have h (a) : ∀ᵐ σ ∂ν.toMeasure, shift a σ ∈ g ⁻¹' E ↔ σ ∈ g ⁻¹' E := by
    filter_upwards [hi a] with σ hσ
    simp only [Set.mem_preimage,hσ]
  rcases he.2.2 (g ⁻¹' E) (hg hE) h with h0 | h1
  · right
    apply ae_iff.mpr
    simp only [not_not]
    exact h0
  · left
    apply ae_iff.mpr
    change ν.toMeasure (g ⁻¹' E)ᶜ = 0
    rw [prob_compl_eq_one_sub (hg hE),h1,tsub_self]

theorem ae_constant_of_ergodic (he : IsErgodicGibbsState β ν) (hg : Measurable g)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) :
    ∃ c, ∀ᵐ σ ∂ν.toMeasure, g σ = c :=
  invariant_ae_constant he hg hi

theorem invariant_mean_of_ergodic (he : IsErgodicGibbsState β ν)
    {F : ℕ → C(SpinConfiguration N, SpinSpace N)} (hg : Measurable g)
    (hf : ∀ n, F n ∈ meanTests N)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (hl : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ))) :
    ∀ᵐ σ ∂ν.toMeasure, g σ = magnetization ν := by
  obtain ⟨c,hc⟩ := ae_constant_of_ergodic he hg hi
  have ht : Tendsto (fun n => ∫ σ, F n σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, g σ ∂ν.toMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (F n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hf n).1) hl
  have heq : (∫ σ, g σ ∂ν.toMeasure) = c := by
    rw [integral_congr_ae (show g =ᵐ[ν.toMeasure] fun _ => c from hc),integral_const,
      probReal_univ,one_smul]
  rw [heq] at ht
  have hm : c = magnetization ν := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).2 ν he.2.1).symm))
  exact hc.mono fun _ h => h.trans hm

variable {phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N)}
  {π ρ : ProbabilityMeasure (MagnetizationSphere N β)}

/-- The law of the invariant mean under a mixture is precisely the parameter
law, viewed in the ambient Euclidean spin space. -/
theorem map_invariant_mean
    (hp : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E)
    (hm : ∀ v, magnetization (phase v) = v.val)
    (he : ∀ v, IsErgodicGibbsState β (phase v)) (hπ : IsPhaseMixture phase π ν)
    {F : ℕ → C(SpinConfiguration N, SpinSpace N)} (hg : Measurable g)
    (hf : ∀ n, F n ∈ meanTests N)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (hl : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ))) :
    ν.toMeasure.map g = π.toMeasure.map Subtype.val := by
  have hk : AEMeasurable (fun v => (phase v).toMeasure) π.toMeasure :=
    (Measure.measurable_of_measurable_coe _ hp).aemeasurable
  have hbind : ν.toMeasure = π.toMeasure.bind (fun v => (phase v).toMeasure) :=
    congrArg ProbabilityMeasure.toMeasure ((phaseMixture_iff_eq hp).mp hπ)
  rw [hbind] at hi hl ⊢
  have hi' : ∀ᵐ v ∂π.toMeasure, ∀ a, ∀ᵐ σ ∂(phase v).toMeasure, g (shift a σ) = g σ :=
    ae_all_iff.mpr fun a => Measure.ae_ae_of_ae_bind hk (hi a)
  have hl' := Measure.ae_ae_of_ae_bind hk hl
  rw [Measure.map_bind hk hg.aemeasurable, ← Measure.bind_dirac_eq_map _ measurable_subtypeVal]
  apply Measure.bind_congr_right
  filter_upwards [hi',hl'] with v hiv hlv
  have hv : g =ᵐ[(phase v).toMeasure] fun _ => v.val :=
    (invariant_mean_of_ergodic (he v) hg hf hiv hlv).mono fun _ h => h.trans (hm v)
  rw [Measure.map_congr hv,Measure.map_const,measure_univ,one_smul]

/-- Uniqueness of the mixing distribution uses the ergodicity of the
components and their prescribed means. -/
theorem mixingLaw_unique
    (hp : ∀ E, MeasurableSet E → Measurable fun v => (phase v).toMeasure E)
    (hm : ∀ v, magnetization (phase v) = v.val)
    (he : ∀ v, IsErgodicGibbsState β (phase v))
    (hπ : IsPhaseMixture phase π ν) (hρ : IsPhaseMixture phase ρ ν) : π = ρ := by
  have ht : IsTranslationInvariant ν := by
    rw [(phaseMixture_iff_eq hp).mp hπ]
    exact translationInvariant_mixture hp π fun v => (he v).2.1
  obtain ⟨g,F,hg,hf,hi,hl⟩ := exists_invariant_mean ht
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).map_injective
  exact (map_invariant_mean hp hm he hπ hg hf hi hl).symm.trans
    (map_invariant_mean hp hm he hρ hg hf hi hl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
