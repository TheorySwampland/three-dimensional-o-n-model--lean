module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
public import ONModel3D.StatisticalMechanics.Lateral.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The joint law of an exterior record and an interior window, and the
coupling that resamples the larger region, os/vector/surface.md, lines 98–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory LayerBridge.Surface
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def read (B : Finset Site) (σ : SpinConfiguration N) : Pattern N B :=
  fun i => σ i.val

theorem continuous_read (B : Finset Site) : Continuous (read (N := N) B) :=
  continuous_pi fun i => continuous_apply i.val

def joint (β : ℝ) (Ω B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Measure (SpinConfiguration N × Pattern N B) :=
  (μ.toMeasure ⊗ₘ specification N β Ω).map (Prod.map id (read B))

instance jointProbability (β : ℝ) (Ω B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : IsProbabilityMeasure (joint β Ω B μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMap (continuous_read B).measurable).aemeasurable).mpr inferInstance

def independent (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Measure (SpinConfiguration N × Pattern N B) :=
  μ.toMeasure.prod (μ.toMeasure.map (read B))

instance readProbability (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    IsProbabilityMeasure (μ.toMeasure.map (read B)) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_read B).measurable.aemeasurable).mpr
    inferInstance

instance independentProbability (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    IsProbabilityMeasure (independent B μ) := by unfold independent; infer_instance

def information {A : Type*} [MeasurableSpace A] (B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (O : SpinConfiguration N → A) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.toMeasure.map (fun σ => (O σ,read B σ)))
    ((μ.toMeasure.map O).prod (μ.toMeasure.map (read B)))

def ratio (β : ℝ) (Ω B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (z : SpinConfiguration N × Pattern N B) : ℝ :=
  windowDensity N B (β,updateLaw β Ω z.1) z.2 / windowDensity N B (β,μ) z.2

theorem ratio_pos (β : ℝ) (Ω B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (z : SpinConfiguration N × Pattern N B) : 0 < ratio β Ω B μ z :=
  div_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)

theorem continuous_ratio (β : ℝ) (Ω B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : Continuous (ratio β Ω B μ) := by
  refine Continuous.div ?_ ((windowDensity N B (β,μ)).continuous.comp continuous_snd)
    (fun _ => (windowDensity_pos _ _ _).ne')
  exact ((windowDensity N B).continuous.comp
    (continuous_const.prodMk ((continuous_updateLaw N β Ω).comp continuous_fst))).eval continuous_snd

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
