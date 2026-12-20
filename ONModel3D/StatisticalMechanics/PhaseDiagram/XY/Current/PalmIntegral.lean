module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmAverage
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed root readings and their sum per site. An integrable Palm reading
has an absolutely summable series at almost every site. This allows the
mass transport argument to be used for the difference of the two colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm

open Filter MeasureTheory
open scoped ENNReal Topology

variable {Ω I : Type*}

/-- Sum at the origin, omitting missing copies. -/
def total (A : I → Set Ω) (g : Ω × I → ℝ) (ω : Ω) : ℝ :=
  ∑' i, (A i).indicator (fun u => g (u,i)) ω

variable [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {μ : Measure Ω} {A B : I → Set Ω} {g : Ω × I → ℝ}

private theorem total_bound (hA : ∀ i, MeasurableSet (A i)) (hg : Integrable g (measure μ A)) :
    (∀ i, AEStronglyMeasurable ((A i).indicator (fun u => g (u,i))) μ) ∧
      (∑' i, ∫⁻ ω, ‖(A i).indicator (fun u => g (u,i)) ω‖ₑ ∂μ) < ∞ := by
  unfold measure at hg
  constructor
  · intro i
    have hi := (integrable_sum_measure_iff.mp hg).1 i
    have ht : IntegrableOn (fun u => g (u,i)) (A i) μ :=
      (measurableEmbedding_prod_mk_right i).integrable_map_iff.mp hi
    exact (ht.integrable_indicator (hA i)).aestronglyMeasurable
  · have h := hg.2
    rw [HasFiniteIntegral,lintegral_sum_measure] at h
    refine lt_of_eq_of_lt (tsum_congr fun i => ?_) h
    simp only [eNorm_indicator_eq_indicator_eNorm,lintegral_indicator (hA i),
      (measurableEmbedding_prod_mk_right i).lintegral_map]

theorem ae_summable_total (hA : ∀ i, MeasurableSet (A i)) (hg : Integrable g (measure μ A)) :
    ∀ᵐ ω ∂μ, Summable (fun i => ‖(A i).indicator (fun u => g (u,i)) ω‖) := by
  obtain ⟨hm,hb⟩ := total_bound hA hg
  have hi : (∫⁻ ω, ∑' i, ‖(A i).indicator (fun u => g (u,i)) ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hm i).eNorm)]
    exact hb.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun i => (hm i).eNorm)) hi] with ω hω
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne

theorem integrable_total (hA : ∀ i, MeasurableSet (A i)) (hg : Integrable g (measure μ A)) :
    Integrable (total A g) μ := by
  obtain ⟨hm,hb⟩ := total_bound hA hg
  refine ⟨AEStronglyMeasurable.tsum hm,?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum (fun i => (hm i).eNorm)]
  exact hb

theorem integral_total (hA : ∀ i, MeasurableSet (A i)) (hg : Integrable g (measure μ A)) :
    (∫ ω, total A g ω ∂μ) = ∫ x, g x ∂measure μ A := by
  obtain ⟨hm,hb⟩ := total_bound hA hg
  unfold measure at hg
  unfold total measure
  rw [integral_tsum hm hb.ne,integral_sum_measure hg]
  refine tsum_congr fun i => ?_
  rw [integral_indicator (hA i),(measurableEmbedding_prod_mk_right i).integral_map]

/-- Changing from actual departures to a reference endpoint does not
change the expected signed total. -/
theorem integral_total_comp (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    {T : Ω × I → Ω × I} (hT : MeasurePreserving T (measure μ A) (measure μ B))
    (hg : Integrable g (measure μ B)) :
    (∫ ω, total A (g ∘ T) ω ∂μ) = ∫ ω, total B g ω ∂μ := by
  rw [integral_total hA (hT.integrable_comp_of_integrable hg),integral_total hB hg]
  have hm : AEStronglyMeasurable g ((measure μ A).map T) := by
    rw [hT.map_eq]
    exact hg.aestronglyMeasurable
  exact (integral_map hT.aemeasurable hm).symm.trans (by rw [hT.map_eq])

/-- Only the part of a reading on an invariant event of zero orbit
average is counted. In particular the event need not have probability one. -/
theorem integral_total_indicator_zero (hA : ∀ i, MeasurableSet (A i))
    (hfin : (∑' i, μ (A i)) < ∞) (hg : Integrable g (measure μ A))
    {f : Ω × I → Ω × I} (hf : MeasurePreserving f (measure μ A) (measure μ A))
    {s : Set (Ω × I)} (hs : MeasurableSet s) (hfs : f ⁻¹' s =ᵐ[measure μ A] s)
    (hzero : ∀ᵐ ω ∂μ, ∀ i, ω ∈ A i → (ω,i) ∈ s →
      Tendsto (birkhoffAverage ℝ f g · (ω,i)) atTop (𝓝 0)) :
    (∫ ω, total A (s.indicator g) ω ∂μ) = 0 := by
  let _ := finite hfin
  have hu : ∀ᵐ x ∂(measure μ A).restrict s,
      Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 0) := by
    rw [ae_restrict_iff' hs,ae_measure_iff hA]
    exact hzero
  rw [integral_total hA (hg.indicator hs),integral_indicator hs,
    setIntegral_eq_of_tendsto_birkhoffAverage_ae hf hg hs.nullMeasurableSet hfs
      (u := fun _ => 0) hu,integral_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm
end
