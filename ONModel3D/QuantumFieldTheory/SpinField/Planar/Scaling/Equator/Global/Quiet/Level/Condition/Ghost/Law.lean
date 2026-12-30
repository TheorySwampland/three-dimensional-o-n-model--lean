module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Origin

/-! The Gibbs law of an arbitrary finite interaction graph whose vertices
are lattice sites, together with independent white readings. One of the
vertices may be a common exterior spin, so this includes a field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Equator.Window (Ramp.Dual.Test Ramp.White.Tag Ramp.White.law)
open Equator.Window.Bridge (Channel Layout UsesPins)
open Equator.Window.Bridge.Channel (Data)

variable {K E : Type} [Fintype K] [Fintype E] {Λ S : Finset Site} {X : ℝ}
    {A : Channel ↥Λ K} {D : Finset Ramp.White.Tag}

/-- The normalized density of a graph on its spins. -/
def pattern (g : NonGaussian.Bridge.Graph ↥Λ E) : ProbabilityMeasure (Pattern 2 Λ) :=
  ⟨(LeeYang.prior ↥Λ 2).withDensity (fun σ => ENNReal.ofReal (density g 1 σ / vacuum g 1)), by
    constructor
    have hc := density_one g
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hc.div_const _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Filter.Eventually.of_forall fun _ => div_nonneg (density_pos g 1 _).le (vacuum_pos g 1).le),
      integral_div,integral_density,div_self (vacuum_pos g 1).ne',ENNReal.ofReal_one]⟩

theorem integral_pattern (g : NonGaussian.Bridge.Graph ↥Λ E) (f : Pattern 2 Λ → ℝ) :
    (∫ σ, f σ ∂(pattern g).toMeasure) =
      (∫ σ, f σ * density g 1 σ ∂LeeYang.prior ↥Λ 2) / vacuum g 1 := by
  have hc := density_one g
  change (∫ σ, f σ ∂(LeeYang.prior ↥Λ 2).withDensity
    (fun σ => ENNReal.ofReal (density g 1 σ / vacuum g 1))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (density_pos g _ _).le (vacuum_pos g _).le),
    smul_eq_mul,mul_comm,mul_div_assoc]

/-- The same law on configurations, with a fixed continuation outside. -/
def graphLaw (g : NonGaussian.Bridge.Graph ↥Λ E) (σ₀ : SpinConfiguration 2) :
    ProbabilityMeasure (SpinConfiguration 2) :=
  (pattern g).map (fillRegion Λ σ₀)

theorem graph_pattern (g : NonGaussian.Bridge.Graph ↥Λ E) (σ₀ : SpinConfiguration 2) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val)
      (graphLaw g σ₀).toMeasure (pattern g).toMeasure := by
  have hm : Measurable (fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  refine ⟨hm, ?_⟩
  rw [graphLaw,ProbabilityMeasure.toMeasure_map,Measure.map_map hm
    (continuous_fill Λ σ₀).measurable]
  have he : ((fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val) ∘
      fillRegion Λ σ₀) = id := by
    funext η i
    simp [fillRegion]
  rw [he,Measure.map_id]

variable (l : Layout A X D) (g : NonGaussian.Bridge.Graph ↥Λ E) (σ₀ : SpinConfiguration 2)

theorem projected :
    MeasurePreserving l.project (Ramp.White.law (graphLaw g σ₀) X)
      (((pattern g).toMeasure.prod (Heat.noise K)).map A.observation) := by
  have hp : MeasurePreserving l.project
      ((graphLaw g σ₀).toMeasure.prod Equator.Window.Ramp.White.noise)
      ((pattern g).toMeasure.prod (Heat.noise K)) :=
    (graph_pattern g σ₀).prod l.read_preserving
  refine ⟨l.project_meas,?_⟩
  rw [Ramp.White.law,Measure.map_map l.project_meas (Equator.Window.Ramp.White.measurable_record X),
    ← hp.map_eq,Measure.map_map A.observation_meas hp.measurable]
  exact congrArg (fun f => (((graphLaw g σ₀).toMeasure).prod Equator.Window.Ramp.White.noise).map f)
    (funext l.project_record)

theorem projected_integral (F : Ramp.Dual.Test (Data ↥Λ K))
    (hf : UsesPins (observedSites Λ S) F.f) :
    (∫ p, F.f (l.project p) ∂Ramp.White.law (graphLaw g σ₀) X) =
      ∫ p, F.f p ∂(A.joint g (observedSites Λ S)).toMeasure := by
  have hi := (F.pull A.observation A.observation_meas).integrable
    ((pattern g).toMeasure.prod (Heat.noise K))
  simp only [Equator.Window.Ramp.Dual.Test.pull,Function.comp_def] at hi
  rw [← integral_map l.project_meas.aemeasurable F.meas.aestronglyMeasurable,
    (projected l g σ₀).map_eq,integral_map A.observation_meas.aemeasurable
      F.meas.aestronglyMeasurable,integral_prod _ hi,A.joint_read _ _ _ hf,← integral_pattern]
  rfl

theorem projected_law {F : Data ↥Λ K → ℝ} (hm : Measurable F)
    (hf : UsesPins (observedSites Λ S) F) :
    (Ramp.White.law (graphLaw g σ₀) X).map (F ∘ l.project) =
      (A.joint g (observedSites Λ S)).toMeasure.map F := by
  ext s hs
  let f := fun p => s.indicator (fun _ => (1:ℝ)) (F p)
  have hu : UsesPins (observedSites Λ S) f := by
    intro ξ η y
    unfold f
    rw [hf ξ η y]
  let u : Ramp.Dual.Test (Data ↥Λ K) := ⟨f,(measurable_const.indicator hs).comp hm,1,by
    intro p
    simp only [f, Set.indicator]
    split <;> simp⟩
  have he := projected_integral l g σ₀ u hu
  let P := Ramp.White.law (graphLaw g σ₀) X
  let Q := (A.joint g (observedSites Λ S)).toMeasure
  have hp := hm.comp l.project_meas
  rw [Measure.map_apply hp hs,Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change P.real ((F ∘ l.project) ⁻¹' s) = Q.real (F ⁻¹' s)
  rw [← integral_indicator_one (hp hs),← integral_indicator_one (hm hs)]
  exact he

theorem integral_project {F : Data ↥Λ K → ℝ} (hm : Measurable F)
    (hf : UsesPins (observedSites Λ S) F) :
    (∫ p, F (l.project p) ∂Ramp.White.law (graphLaw g σ₀) X) =
      ∫ p, F p ∂(A.joint g (observedSites Λ S)).toMeasure := by
  have h := congrArg (fun ρ => ∫ t : ℝ, id t ∂ρ) (projected_law l g σ₀ hm hf)
  rw [integral_map (hm.comp l.project_meas).aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hm.aemeasurable measurable_id.aestronglyMeasurable] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
