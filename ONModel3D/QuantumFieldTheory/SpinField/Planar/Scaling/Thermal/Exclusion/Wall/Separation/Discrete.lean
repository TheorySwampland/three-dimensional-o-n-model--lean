module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Code

/-! Tightness of the actual angular labels follows from the single
event limits whenever those limits form a probability distribution.
No uniform convergence over the charge group is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology Classical

variable {Γ Ω ι : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {L : ι → Spin → Γ} {b : Ω → Γ}

theorem Tight.of_marginal (hl : ∀ i, Measurable (L i)) (hb : Measurable b)
    (h : ∀ k, Tendsto (fun i => vacuum.real {σ | L i σ = k}) l
      (𝓝 (μ.real {x | b x = k}))) : Tight l L := by
  let A := fun s : Finset Γ => b ⁻¹' (s : Set Γ)
  have hm : Monotone A := fun _ _ h => Set.preimage_mono (Finset.coe_subset.mpr h)
  have ha : (⋃ s, A s) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨{b x},?_⟩
    exact Finset.mem_singleton_self _
  have ht : Tendsto (fun s => μ.real (A s)) atTop (𝓝 1) := by
    have hp := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [ha,measure_univ] at hp
    simpa only [ENNReal.toReal_one,Function.comp_def,Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hp
  intro ε hε
  obtain ⟨s,hs⟩ := (ht.eventually_const_lt (sub_lt_self (1:ℝ) hε)).exists
  have he : Tendsto (fun i => vacuum.real (L i ⁻¹' (s : Set Γ))) l (𝓝 (μ.real (A s))) := by
    unfold A
    rw [← sum_measureReal_preimage_singleton s (fun k _ => hb (measurableSet_singleton k))]
    refine (tendsto_finsetSum s fun k _ => h k).congr fun i => ?_
    exact sum_measureReal_preimage_singleton s (fun k _ => hl i (measurableSet_singleton k))
  refine ⟨s,?_⟩
  filter_upwards [he.eventually_const_lt hs] with i hi
  change vacuum.real (L i ⁻¹' (s : Set Γ))ᶜ < ε
  rw [probReal_compl_eq_one_sub (hl i s.measurableSet)]
  linarith only [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
