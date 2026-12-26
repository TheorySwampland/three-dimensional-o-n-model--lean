module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.TietzeExtension

/-! Compactness of the set of plans and attainment for continuous costs on a compact box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {K : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The marginal conditions are closed under weak convergence. -/
theorem isClosed_plans (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsClosed {π : ProbabilityMeasure (E × E) | IsPlan μ ν π} := by
  let p : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let q : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  have e : {π : ProbabilityMeasure (E × E) | IsPlan μ ν π} =
      {π : ProbabilityMeasure (E × E) | π.map Prod.fst = p} ∩
        {π : ProbabilityMeasure (E × E) | π.map Prod.snd = q} := by
    ext π
    constructor
    · intro h
      change IsPlan μ ν π at h
      exact ⟨ProbabilityMeasure.toMeasure_injective h.fst,
        ProbabilityMeasure.toMeasure_injective h.snd⟩
    · rintro ⟨h, h'⟩
      exact ⟨congrArg ProbabilityMeasure.toMeasure h, congrArg ProbabilityMeasure.toMeasure h'⟩
  rw [e]
  exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)

/-- Compact marginals give a common compact support for all plans. -/
theorem isCompact_plans (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) :
    IsCompact {π : ProbabilityMeasure (E × E) | IsPlan μ ν π} := by
  refine IsCompact.of_isClosed_subset (isCompact_closure_of_isTightMeasureSet ?_)
    (isClosed_plans μ ν) subset_closure
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ =>
    ⟨K ×ˢ K, hK.prod hK, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  change IsPlan μ ν π at hπ
  exact (show (π : Measure (E × E)) (K ×ˢ K)ᶜ = 0 from hπ.ae_prod hμ hν).le.trans bot_le

omit [IsProbabilityMeasure ν] in
theorem IsPlan.integrable {π : Measure (E × E)} (h : IsPlan μ ν π)
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    {C : E × E → ℝ} (hC : ContinuousOn C (K ×ˢ K)) : Integrable C π := by
  have := h.probability
  have hc : IntegrableOn C (K ×ˢ K) π := hC.integrableOn_compact (hK.prod hK)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (h.ae_prod hμ hν)] at hc

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem continuousOn_integral_plans (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    {C : E × E → ℝ} (hC : ContinuousOn C (K ×ˢ K)) :
    ContinuousOn (fun π : ProbabilityMeasure (E × E) => ∫ z, C z ∂(π : Measure (E × E)))
      {π | IsPlan μ ν π} := by
  have : CompactSpace (K ×ˢ K) := isCompact_iff_compactSpace.1 (hK.prod hK)
  let c := BoundedContinuousFunction.mkOfCompact
    (ContinuousMap.mk _ (continuousOn_iff_continuous_domRestrict.1 hC))
  obtain ⟨g, -, hg⟩ := c.exists_norm_eq_domRestrict_eq_of_closed (hK.prod hK).isClosed
  refine (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousOn.congr ?_
  intro π hπ
  change IsPlan μ ν π at hπ
  apply integral_congr_ae
  filter_upwards [hπ.ae_prod hμ hν] with z hz
  exact congrArg (fun f => f ⟨z, hz⟩) hg.symm

/-- A continuous cost attains its minimum over plans between compactly supported laws. -/
theorem exists_optimal (C : E × E → ℝ) (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) (hC : ContinuousOn C (K ×ˢ K)) :
    ∃ π, IsOptimal μ ν C π := by
  obtain ⟨π, hπ, hm⟩ := (isCompact_plans hK hμ hν).exists_isMinOn
    ⟨⟨μ.prod ν, inferInstance⟩, IsPlan.prod⟩ (continuousOn_integral_plans hK hμ hν hC)
  exact ⟨π, hπ, fun ρ hρ => hm (a := ⟨ρ, hρ.probability⟩) hρ⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
