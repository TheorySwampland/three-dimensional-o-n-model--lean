module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Layout
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! The labelled finite white law and the prior-weighted joint law
of pins and scalar reports give the same distribution on every
measurable function of the observed coordinates. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open StatisticalMechanics.LayerBridge.Capacity (splice splice_preserving)
open Ramp.Dual (Test)
open Ramp.White (Tag Sample On)
open Channel (Data)
variable {K I E : Type} [Fintype K] [Fintype I] [Fintype E] [DecidableEq I]

/-- A function of the first record may see the marked spins,
but must ignore all the unused coordinates of the Haar variable. -/
def UsesPins (S : Finset I) (F : Data I K → ℝ) : Prop :=
  ∀ ξ η y, F (ξ,y) = F (splice S η ξ,y)

theorem pin_average (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (F : Test (I → Spin 2)) :
    (∫ ξ, ∫ η, F.f (splice S η ξ) ∂(hidden g S ξ).toMeasure ∂(pins g S).toMeasure) =
      (∫ σ, F.f σ * density g 1 σ ∂LeeYang.prior I 2) / vacuum g 1 := by
  have hp : MeasurePreserving (fun p : (I → Spin 2) × (I → Spin 2) => splice S p.2 p.1)
      ((LeeYang.prior I 2).prod (LeeYang.prior I 2)) (LeeYang.prior I 2) :=
    measurePreserving_snd.comp (splice_preserving S)
  have hi : Integrable (fun σ => F.f σ * density g 1 σ) (LeeYang.prior I 2) :=
    ((density_one g).integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
      F.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun σ =>
        (Real.norm_eq_abs _).trans_le (F.bound σ))
  have ha := hp.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at ha
  have hh := integral_map (f := fun σ => F.f σ * density g 1 σ)
    hp.aemeasurable (F.meas.mul (density_one g).measurable).aestronglyMeasurable
  rw [hp.map_eq,integral_prod _ ha] at hh
  rw [integral_pins,hh]
  simp only [integral_hidden,div_mul_cancel₀ _ (fixed_pos g S _ _).ne']

namespace Channel

variable (A : Channel I K) (F : Test (Data I K))

def observation (p : Data I K) : Data I K := (p.1,A.signal p.1 + p.2)

omit [DecidableEq I] in
theorem observation_meas : Measurable A.observation :=
  measurable_fst.prodMk ((A.signal_cont.measurable.comp measurable_fst).add measurable_snd)

def noisy : Test (I → Spin 2) where
  f σ := ∫ z, F.f (A.observation (σ,z)) ∂Heat.noise K
  K := F.K
  meas := (F.meas.comp A.observation_meas).stronglyMeasurable.integral_prod_right'.measurable
  bound σ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := Heat.noise K)
      (f := fun z => F.f (A.observation (σ,z))) (C := F.K)
      (ae_of_all _ fun z => ?_)).trans_eq (by rw [probReal_univ,mul_one])
    rw [Real.norm_eq_abs]
    exact F.bound _

theorem joint_read (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (hf : UsesPins S F.f) :
    (∫ p, F.f p ∂(A.joint g S).toMeasure) =
      (∫ σ, (A.noisy F).f σ * density g 1 σ ∂LeeYang.prior I 2) / vacuum g 1 := by
  rw [A.average_joint g S F.meas F.bound,← pin_average g S]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hm := Heat.measurable_read (A.input_cont S ξ).measurable 1
  have hh : Measurable fun y => F.f (ξ,y) := F.meas.comp (measurable_const.prodMk measurable_id)
  have hi := (F.pull (fun p => (ξ,Heat.read (A.input S ξ) 1 p))
    (measurable_const.prodMk hm)).integrable ((hidden g S ξ).toMeasure.prod (Heat.noise K))
  simp only [Test.pull,Function.comp_def] at hi
  dsimp only
  rw [Channel.reports, Heat.observed,integral_map hm.aemeasurable hh.aestronglyMeasurable,
    integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Heat.read,one_smul,input,observation]
  exact hf ξ η _

end Channel

variable {Λ S : Finset Site} {β X : ℝ} {A : Channel ↥Λ K} {D : Finset Tag}

theorem free_pattern (β : ℝ) (Λ : Finset Site) (σ₀ : SpinConfiguration 2) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val)
      (volumeLaw β Λ 0 σ₀).toMeasure (patternLaw (N := 2) β Λ 0).toMeasure := by
  have hm : Measurable (fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  refine ⟨hm, ?_⟩
  rw [volumeLaw,ProbabilityMeasure.toMeasure_map,Measure.map_map hm
    (continuous_fill Λ σ₀).measurable]
  have he : ((fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val) ∘
      fillRegion Λ σ₀) = id := by
    funext η i
    simp [fillRegion]
  rw [he,Measure.map_id]

namespace Layout

variable (l : Layout A X D) (σ₀ : SpinConfiguration 2)

theorem projected (β : ℝ) :
    MeasurePreserving l.project (Ramp.White.law (volumeLaw β Λ 0 σ₀) X)
      (((patternLaw (N := 2) β Λ 0).toMeasure.prod (Heat.noise K)).map A.observation) := by
  have hp : MeasurePreserving l.project ((volumeLaw β Λ 0 σ₀).toMeasure.prod Ramp.White.noise)
      ((patternLaw (N := 2) β Λ 0).toMeasure.prod (Heat.noise K)) :=
    (free_pattern β Λ σ₀).prod l.read_preserving
  refine ⟨l.project_meas,?_⟩
  rw [Ramp.White.law,Measure.map_map l.project_meas (Ramp.White.measurable_record X),
    ← hp.map_eq,Measure.map_map A.observation_meas hp.measurable]
  exact congrArg (fun f => (((volumeLaw β Λ 0 σ₀).toMeasure).prod Ramp.White.noise).map f)
    (funext l.project_record)

theorem projected_integral (hβ : 0 ≤ β) (F : Test (Data ↥Λ K))
    (hf : UsesPins (observedSites Λ S) F.f) :
    (∫ p, F.f (l.project p) ∂Ramp.White.law (volumeLaw β Λ 0 σ₀) X) =
      ∫ p, F.f p ∂(A.joint (freeGraph hβ Λ) (observedSites Λ S)).toMeasure := by
  have hi := (F.pull A.observation A.observation_meas).integrable
    ((patternLaw (N := 2) β Λ 0).toMeasure.prod (Heat.noise K))
  simp only [Test.pull,Function.comp_def] at hi
  rw [← integral_map l.project_meas.aemeasurable F.meas.aestronglyMeasurable,
    (l.projected σ₀ β).map_eq,integral_map A.observation_meas.aemeasurable
      F.meas.aestronglyMeasurable,integral_prod _ hi,A.joint_read _ _ _ hf,← integral_density]
  change (∫ σ, (A.noisy F).f σ ∂(patternLaw (N := 2) β Λ 0).toMeasure) = _
  rw [integral_patternLaw]
  simp only [free_density]
  rfl

theorem projected_law (hβ : 0 ≤ β) {F : Data ↥Λ K → ℝ} (hm : Measurable F)
    (hf : UsesPins (observedSites Λ S) F) :
    (Ramp.White.law (volumeLaw β Λ 0 σ₀) X).map (F ∘ l.project) =
      (A.joint (freeGraph hβ Λ) (observedSites Λ S)).toMeasure.map F := by
  ext s hs
  let f := fun p => s.indicator (fun _ => (1:ℝ)) (F p)
  have hu : UsesPins (observedSites Λ S) f := by
    intro ξ η y
    unfold f
    rw [hf ξ η y]
  let u : Test (Data ↥Λ K) := ⟨f,(measurable_const.indicator hs).comp hm,1,by
    intro p
    simp only [f, Set.indicator]
    split <;> simp⟩
  have he := l.projected_integral σ₀ hβ u hu
  let P := Ramp.White.law (volumeLaw β Λ 0 σ₀) X
  let Q := (A.joint (freeGraph hβ Λ) (observedSites Λ S)).toMeasure
  have hp := hm.comp l.project_meas
  rw [Measure.map_apply hp hs,Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change P.real ((F ∘ l.project) ⁻¹' s) = Q.real (F ⁻¹' s)
  rw [← integral_indicator_one (hp hs),← integral_indicator_one (hm hs)]
  exact he

end Layout

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
