module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Hermite
import Mathlib.Topology.MetricSpace.PiNat

/-! Joint weak compactness in the strong dual of vector Schwartz space.
The metric carrier is a product, but its probability law is the image of
the original joint law, with all correlations retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set Filter
open scoped ENNReal Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField RadiusCube)

variable {N : ℕ+}

/-- A coupled family with tight marginals is tight on the product. -/
private theorem tight_joint {ι X Ω : Type} [Countable ι]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Ω]
    (laws : ℕ → ProbabilityMeasure Ω) (e : Ω → ι → X)
    (he : ∀ i, Measurable (fun ω => e ω i))
    (ht : ∀ i, IsTightMeasureSet (range fun j =>
      Measure.map (fun ω => e ω i) (laws j).toMeasure)) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure (ι → X)) : Measure (ι → X)) |
      ρ ∈ range (fun j => (laws j).map e)} := by
  have hm : Measurable e := Measurable.of_eval he
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK hmass using fun i =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht i) _ (hδ i)
  refine ⟨{u | ∀ i, u i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm
    (isCompact_pi_infinite hK).measurableSet.compl]
  have hsub : e ⁻¹' {u | ∀ i, u i ∈ K i}ᶜ ⊆ ⋃ i, (fun ω => e ω i) ⁻¹' (K i)ᶜ := by
    intro ω hω
    exact mem_iUnion.mpr (not_forall.mp hω)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_trans ?_ hs.le))
  exact tsum_le_tsum fun i =>
    (Measure.le_map_apply (he i).aemeasurable _).trans (hmass i _ (mem_range_self j))

/-- One strict subsequence for the joint law under a uniform covariance
estimate on each scalar component. The seminorms need not agree. -/
theorem exists_weak_subseq (laws : ℕ → FieldLaw N)
    (h : ∀ i : Fin N, ∃ (p : Seminorm ℝ RealTest) (A : ℝ), Continuous p ∧ 0 ≤ A ∧
      ∀ j (f : RealTest),
      Integrable (fun ω : Field N => (ω (componentTest i f))^2) (laws j).toMeasure ∧
      (∫ ω, (ω (componentTest i f))^2 ∂(laws j).toMeasure) ≤ A * (p f)^2) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ Tendsto (laws ∘ k) atTop (𝓝 μ) := by
  let ρ (i : Fin N) (j : ℕ) := (laws j).map (component i)
  have H (i : Fin N) :
      ∃ (enc : TemperedField → RadiusCube) (r : C(RadiusCube, TemperedField)),
        Measurable enc ∧ (∀ j, r ∘ enc =ᵐ[(ρ i j).toMeasure] id) ∧
        IsTightMeasureSet (range fun j => Measure.map enc (ρ i j).toMeasure) := by
    obtain ⟨p, A, hp, hA, hc⟩ := h i
    have hg (f : RealTest) : Continuous (fun u : TemperedField => (u f)^2) :=
      (continuous_eval_const f).pow 2
    refine exists_hermite_encoding (ρ i) p hp A hA (fun j f => ?_) (fun j f => ?_)
    · unfold ρ
      rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
        (hg f).aestronglyMeasurable (component i).continuous.measurable.aemeasurable]
      exact (hc j f).1
    · unfold ρ
      rw [ProbabilityMeasure.toMeasure_map, integral_map
        (component i).continuous.measurable.aemeasurable (hg f).aestronglyMeasurable]
      exact (hc j f).2
  choose enc r henc hr ht using H
  let e (ω : Field N) (i : Fin N) := enc i (component i ω)
  let D (u : Fin N → RadiusCube) : Field N := assemble (fun i => r i (u i))
  have he (i : Fin N) : Measurable (fun ω => e ω i) :=
    (henc i).comp (component i).continuous.measurable
  have hD : Continuous D := (continuous_assemble N).comp
    (continuous_pi fun i => (r i).continuous.comp (continuous_apply i))
  have hrec (j : ℕ) : D ∘ e =ᵐ[(laws j).toMeasure] id := by
    have hall : ∀ᵐ ω ∂(laws j).toMeasure, ∀ i, r i (e ω i) = component i ω := by
      rw [ae_all_iff]
      intro i
      exact ae_of_ae_map (component i).continuous.measurable.aemeasurable (hr i j)
    filter_upwards [hall] with ω hω
    exact (congrArg assemble (funext hω)).trans (assemble_component ω)
  let := PiCountable.metricSpace (F := fun _ : ℕ => Set.Icc (-1 : ℝ) 1)
  have hT := tight_joint laws e he (fun i => by
    apply (ht i).subset
    rintro _ ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    exact Measure.map_map (henc i) (component i).continuous.measurable)
  have hC := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨ν, _, k, hk, hν⟩ := hC.tendsto_subseq (fun j => subset_closure (mem_range_self j))
  refine ⟨k, ν.map D, hk, ?_⟩
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hD).congr
  intro j
  apply Subtype.ext
  change Measure.map D (Measure.map e (laws (k j)).toMeasure) = _
  rw [Measure.map_map hD.measurable (Measurable.of_eval he),
    Measure.map_congr (hrec (k j)), Measure.map_id]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
