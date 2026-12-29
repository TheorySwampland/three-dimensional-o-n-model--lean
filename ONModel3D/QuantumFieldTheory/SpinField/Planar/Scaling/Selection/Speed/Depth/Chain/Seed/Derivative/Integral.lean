module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A closed interval inside the neighborhood of a differentiation
point gives a uniform derivative bound on compact spin space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Filter MeasureTheory Set
open scoped Topology

theorem local_derivative {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t : ℝ} {A B : ℝ → Ω → ℝ}
    (h : ∀ᶠ r in 𝓝 t, Continuous (A r) ∧ ∀ σ,
      ContinuousAt (Function.uncurry B) (r,σ) ∧ HasDerivAt (fun u => A u σ) (B r σ) r) :
    HasDerivAt (fun u => ∫ σ, A u σ ∂μ) (∫ σ, B t σ ∂μ) t := by
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨u,hau,hut⟩ := exists_between hab.1
  obtain ⟨v,htv,hvb⟩ := exists_between hab.2
  let I := Icc u v
  have hI : I ∈ 𝓝 t := Icc_mem_nhds hut htv
  have hlocal (r : ℝ) (hr : r ∈ I) : Continuous (A r) ∧ ∀ σ,
      ContinuousAt (Function.uncurry B) (r,σ) ∧ HasDerivAt (fun s => A s σ) (B r σ) r :=
    hsub (Icc_subset_Ioo hau hvb hr)
  have hB : ContinuousOn (Function.uncurry B) (I ×ˢ (univ : Set Ω)) :=
    fun x hx => ((hlocal x.1 hx.1).2 x.2).1.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hB
  have h₀ := h.self_of_nhds
  have ht : Continuous (B t) := by
    have hs : Continuous (fun σ : Ω => (t,σ)) := continuous_const.prodMk continuous_id
    exact continuous_iff_continuousAt.mpr fun σ => ((h₀.2 σ).1).comp hs.continuousAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := A) (F' := B)
    (bound := fun _ => C) hI (h.mono fun _ hr => hr.1.aestronglyMeasurable)
    (h₀.1.integrable_of_hasCompactSupport (.of_compactSpace _)) ht.aestronglyMeasurable
    (.of_forall fun σ r hr => hC (r,σ) ⟨hr,mem_univ _⟩) (integrable_const C)
    (.of_forall fun σ r hr => ((hlocal r hr).2 σ).2)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
