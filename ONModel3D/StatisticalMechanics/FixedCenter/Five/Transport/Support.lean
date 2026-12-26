module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Endpoint
import Mathlib.Analysis.Convex.Topology

/-! A positive continuous density fills its whole box. Consequently every source and
every target has a contact partner in the compact support of the plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {c : ℝ → ℝ}
  {φ ψ p q : (ι → ℝ) → ℝ} {a d : ι → ℝ} {μ ν : Measure (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem HasDensity.restrict_absolutelyContinuous (hp : HasDensity K p μ)
    (hK : MeasurableSet K) : volume.restrict K ≪ μ := by
  rw [hp.eq]
  refine withDensity_absolutelyContinuous' (hp.continuousOn.aemeasurable hK).ennreal_ofReal ?_
  filter_upwards [ae_restrict_mem hK] with x hx
  exact (ENNReal.ofReal_pos.mpr (hp.pos x hx)).ne'

theorem HasDensity.support [IsProbabilityMeasure μ] (hp : HasDensity (Icc a d) p μ) :
    μ.support = Icc a d := by
  have h : (interior (Icc a d)).Nonempty := hp.ae_interior.exists
  have e := (convex_Icc (𝕜 := ℝ) a d).closure_interior_eq_closure_of_nonempty_interior h
  rw [isClosed_Icc.closure_eq] at e
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed isClosed_Icc (hp.ae_mem measurableSet_Icc)) ?_
  rw [← e]
  refine closure_minimal ?_ Measure.isClosed_support
  intro x hx
  apply (hp.restrict_absolutelyContinuous measurableSet_Icc).support_mono
  exact Measure.interior_inter_support ⟨hx, by simp [Measure.support_eq_univ]⟩

theorem IsPlan.support_subset (h : IsPlan μ ν π) (hp : HasDensity K p μ)
    (hq : HasDensity K q ν) (hK : IsClosed K) : π.support ⊆ K ×ˢ K :=
  Measure.support_subset_of_isClosed (hK.prod hK)
    (h.ae_prod (hp.ae_mem hK.measurableSet) (hq.ae_mem hK.measurableSet))

theorem IsPlan.isCompact_support (h : IsPlan μ ν π) (hp : HasDensity K p μ)
    (hq : HasDensity K q ν) (hK : IsCompact K) : IsCompact π.support :=
  (hK.prod hK).of_isClosed_subset Measure.isClosed_support (h.support_subset hp hq hK.isClosed)

private theorem support_project {f : P → E} (hf : Continuous f) (h : π.map f = μ)
    (hK : IsCompact π.support) : μ.support ⊆ f '' π.support := by
  have hc := (hK.image hf).isClosed
  refine Measure.support_subset_of_isClosed hc ?_
  rw [← h, mem_ae_iff, Measure.map_apply hf.measurable hc.isOpen_compl.measurableSet]
  exact measure_mono_null (t := π.supportᶜ) (fun ⦃x⦄ hx hxs => hx (mem_image_of_mem _ hxs)) Measure.measure_compl_support

theorem IsPlan.support_fst [IsProbabilityMeasure μ] (h : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    Prod.fst '' π.support = Icc a d := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hz =>
    (h.support_subset hp hq isClosed_Icc hz).1) ?_
  rw [← hp.support]
  exact support_project continuous_fst h.fst (h.isCompact_support hp hq isCompact_Icc)

theorem IsPlan.support_snd [IsProbabilityMeasure ν] (h : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    Prod.snd '' π.support = Icc a d := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hz =>
    (h.support_subset hp hq isClosed_Icc hz).2) ?_
  rw [← hq.support]
  exact support_project continuous_snd h.snd (h.isCompact_support hp hq isCompact_Icc)

theorem Dual.eq_of_mem_support (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {z : P} (hz : z ∈ π.support) : φ z.1 + ψ z.2 = cost c z :=
  Measure.support_subset_of_isClosed
    (isClosed_eq ((h.left.choose_spec.continuous.comp continuous_fst).add
      (h.right.choose_spec.continuous.comp continuous_snd)) (continuous_cost hc.contDiff.continuous))
    h.eq hz

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
