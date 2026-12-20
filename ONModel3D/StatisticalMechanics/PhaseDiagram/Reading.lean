module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
public import ONModel3D.StatisticalMechanics.Recovery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Recover the expectations of a countable determining set of tests from
one configuration sampled from a mixture of ergodic Gibbs laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open TopologicalSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : C(SpinConfiguration N,ℝ)} {g : SpinConfiguration N → ℝ}

def readingTests (F : C(SpinConfiguration N,ℝ)) : Set C(SpinConfiguration N,ℝ) :=
  {G | (∀ σ, ‖G σ‖ ≤ ‖F‖) ∧ ∀ μ : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant μ → readings μ G = readings μ F}

theorem convex_readingTests (F : C(SpinConfiguration N,ℝ)) : Convex ℝ (readingTests F) := by
  intro G hG H hH a b ha hb hab
  constructor
  · intro σ
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hG.1 σ) ha)
      (mul_le_mul_of_nonneg_left (hH.1 σ) hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  · intro μ ht
    have hu := hG.2 μ ht
    have hv := hH.2 μ ht
    simp only [readings,ContinuousMap.add_apply,ContinuousMap.smul_apply] at hu hv ⊢
    rw [integral_add,integral_smul,integral_smul,hu,hv,← add_smul,hab,one_smul]
    · exact (continuous_const_smul a |>.comp G.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact (continuous_const_smul b |>.comp H.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)

theorem shift_readingTest (a : Site) {G : C(SpinConfiguration N,ℝ)} (hG : G ∈ readingTests F) :
    G.comp ⟨_,continuous_shift a⟩ ∈ readingTests F := by
  refine ⟨fun σ => hG.1 (shift a σ),fun μ ht => ?_⟩
  rw [← hG.2 μ ht]
  exact (integral_translate a μ G.continuous).symm.trans
    (congrArg (fun ρ => readings ρ G) ((translationInvariant_iff μ).mp ht a))

def InvariantReading (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N,ℝ)) (g : SpinConfiguration N → ℝ) : Prop :=
  Measurable g ∧ (∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) ∧
    ∃ G : ℕ → C(SpinConfiguration N,ℝ), (∀ n, G n ∈ readingTests F) ∧
      ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => G n σ) atTop (𝓝 (g σ))

theorem exists_invariant_reading (ht : IsTranslationInvariant ν) (F : C(SpinConfiguration N,ℝ)) :
    ∃ g, InvariantReading ν F g := by
  obtain ⟨g,G,hg,hG,hi,hl⟩ :=
    exists_invariant_approximation ht (convex_readingTests F)
      ⟨F,F.norm_coe_le_norm,fun _ _ => rfl⟩ (fun a _ h => shift_readingTest a h)
  exact ⟨g,hg,hi,G,hG,hl⟩

theorem InvariantReading.eq (h : InvariantReading ν F g) (he : IsErgodicGibbsState β ν) :
    ∀ᵐ σ ∂ν.toMeasure, g σ = readings ν F := by
  obtain ⟨hg,hi,G,hG,hl⟩ := h
  obtain ⟨c,hc⟩ := invariant_ae_constant he hg hi
  have ht : Tendsto (fun n => ∫ σ, G n σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, g σ ∂ν.toMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (G n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hG n).1) hl
  rw [integral_congr_ae (show g =ᵐ[ν.toMeasure] fun _ => c from hc),integral_const,
    probReal_univ,one_smul] at ht
  have hm : c = readings ν F :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hG n).2 ν he.2.1).symm))
  exact hc.mono fun _ h => h.trans hm

variable {A : Type*} [MeasurableSpace A] {P : A → ProbabilityMeasure (SpinConfiguration N)}
  {π : ProbabilityMeasure A}

theorem InvariantReading.component (h : InvariantReading ν F g)
    (hp : ∀ E, MeasurableSet E → Measurable fun a => (P a).toMeasure E)
    (hm : ν = mixture P hp π) :
    ∀ᵐ a ∂π.toMeasure, InvariantReading (P a) F g := by
  subst ν
  obtain ⟨hg,hi,G,hG,hl⟩ := h
  have hk : AEMeasurable (fun a => (P a).toMeasure) π.toMeasure :=
    (Measure.measurable_of_measurable_coe _ hp).aemeasurable
  have hi' : ∀ᵐ a ∂π.toMeasure, ∀ b, ∀ᵐ σ ∂(P a).toMeasure, g (shift b σ) = g σ :=
    ae_all_iff.mpr fun b => Measure.ae_ae_of_ae_bind hk (hi b)
  filter_upwards [hi',Measure.ae_ae_of_ae_bind hk hl] with a ha ha'
  exact ⟨hg,ha,G,hG,ha'⟩

def readingSequence (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) : ℝ :=
  readings ν (denseSeq C(SpinConfiguration N,ℝ) n)

theorem continuous_readingSequence (N : ℕ+) : Continuous (readingSequence (N := N)) :=
  continuous_pi fun n => ProbabilityMeasure.continuous_integral_continuousMap
    (denseSeq C(SpinConfiguration N,ℝ) n)

theorem readingSequence_injective (N : ℕ+) : Function.Injective (readingSequence (N := N)) := by
  intro μ ν h
  apply readings_injective
  have hc (ρ : ProbabilityMeasure (SpinConfiguration N)) : Continuous (readings ρ) :=
    (testIntegral ρ.toMeasure).continuous
  exact (denseRange_denseSeq _).equalizer (hc μ) (hc ν) h


def invariantReadings (ht : IsTranslationInvariant ν) (σ : SpinConfiguration N) (n : ℕ) : ℝ :=
  (exists_invariant_reading ht (denseSeq C(SpinConfiguration N,ℝ) n)).choose σ

theorem invariantReadings_spec (ht : IsTranslationInvariant ν) (n : ℕ) :
    InvariantReading ν (denseSeq C(SpinConfiguration N,ℝ) n) (fun σ => invariantReadings ht σ n) :=
  (exists_invariant_reading ht _).choose_spec

theorem measurable_invariantReadings (ht : IsTranslationInvariant ν) :
    Measurable (invariantReadings ht) :=
  Measurable.of_eval fun n => (invariantReadings_spec ht n).1

variable [TopologicalSpace A] [OpensMeasurableSpace A]

/-- The law of the expectation sequence in any ergodic decomposition is
determined by the barycenter. -/
theorem map_invariantReadings (ht : IsTranslationInvariant ν)
    (hc : Continuous P) (he : ∀ a, IsErgodicGibbsState β (P a))
    (hm : ν = mixture P (measurable_event_of_continuous hc) π) :
    ν.toMeasure.map (invariantReadings ht) = π.toMeasure.map (readingSequence ∘ P) := by
  have hp := measurable_event_of_continuous hc
  have hk : AEMeasurable (fun a => (P a).toMeasure) π.toMeasure :=
    (Measure.measurable_of_measurable_coe _ hp).aemeasurable
  have h : ∀ᵐ a ∂π.toMeasure, invariantReadings ht =ᵐ[(P a).toMeasure]
      fun _ => readingSequence (P a) := by
    have hh := ae_all_iff.mpr fun n => (invariantReadings_spec ht n).component hp hm
    filter_upwards [hh] with a ha
    exact (ae_all_iff.mpr fun n => (ha n).eq (he a)).mono fun _ hσ => funext hσ
  have hbind : ν.toMeasure = π.toMeasure.bind (fun a => (P a).toMeasure) :=
    congrArg ProbabilityMeasure.toMeasure hm
  rw [hbind,Measure.map_bind hk (measurable_invariantReadings ht).aemeasurable,
    ← Measure.bind_dirac_eq_map _ ((continuous_readingSequence N).comp hc).measurable]
  apply Measure.bind_congr_right
  filter_upwards [h] with a ha
  rw [Measure.map_congr ha,Measure.map_const,measure_univ,one_smul]
  rfl

variable {B : Type*} [MeasurableSpace B] [TopologicalSpace B] [OpensMeasurableSpace B]
  {Q : B → ProbabilityMeasure (SpinConfiguration N)} {ρ : ProbabilityMeasure B}

/-- If a second continuous decomposition has compact parameter space, it
contains every ergodic component of the first on its full support. -/
theorem range_ergodic_mixture [π.toMeasure.IsOpenPosMeasure] [CompactSpace B]
    (hc : Continuous P) (hd : Continuous Q) (he : ∀ a, IsErgodicGibbsState β (P a))
    (hf : ∀ b, IsErgodicGibbsState β (Q b))
    (hm : mixture P (measurable_event_of_continuous hc) π =
      mixture Q (measurable_event_of_continuous hd) ρ) (a : A) : ∃ b, Q b = P a := by
  have ht := translationInvariant_mixture (P := P) (measurable_event_of_continuous hc) π
    (fun x => (he x).2.1)
  have heq := (map_invariantReadings ht hc he (π := π) rfl).symm.trans
    (map_invariantReadings ht hd hf hm)
  let K := Set.range (readingSequence ∘ Q)
  have hK : IsClosed K := (isCompact_range ((continuous_readingSequence N).comp hd)).isClosed
  have h0 : π.toMeasure ((readingSequence ∘ P) ⁻¹' Kᶜ) = 0 := by
    rw [← Measure.map_apply ((continuous_readingSequence N).comp hc).measurable
      hK.isOpen_compl.measurableSet,heq,Measure.map_apply
        ((continuous_readingSequence N).comp hd).measurable hK.isOpen_compl.measurableSet]
    rw [show (readingSequence ∘ Q) ⁻¹' Kᶜ = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx => hx (Set.mem_range_self x),measure_empty]
  have ha : readingSequence (P a) ∈ K := by
    by_contra hn
    exact (hK.isOpen_compl.preimage ((continuous_readingSequence N).comp hc)).measure_pos
      π.toMeasure ⟨a,hn⟩ |>.ne' <| h0
  obtain ⟨b,hb⟩ := ha
  exact ⟨b,readingSequence_injective N hb⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
