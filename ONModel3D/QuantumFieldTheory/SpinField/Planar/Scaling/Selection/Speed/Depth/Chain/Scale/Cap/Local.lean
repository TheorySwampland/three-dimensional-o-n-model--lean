module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Extend a locally vanishing observation to a null sequence,
without a rate and without a regularity assumption on the space
of field laws. Shrink the visit in the coordinate law instead. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {s₀ ℓ : ℝ} {P : ℕ → Prop}

theorem extend {X : Type*} [NormedAddCommGroup X] {d : ℕ → X}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (hℓ : 0 < ℓ)
    (ha : ∀ᶠ n in visit ν S p Q s₀ ℓ, P n)
    (hd : ∀ μ ∈ clusterLaws ν S p, (visit ν S p μ s₀ ℓ).NeBot →
      (∀ᶠ n in visit ν S p μ s₀ ℓ, P n) → Tendsto d (visit ν S p μ s₀ ℓ) (𝓝 0)) :
    ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[visit ν S p Q s₀ ℓ] d := by
  classical
  let Y (n : ℕ) := law ν S (probeUnit ν S p) (mesh s₀ ℓ n)
  let π (R : FieldLaw 2) := R.map (OrderedPhase.fieldCoordinates (N := 2))
  have hc : Continuous π :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective π := fun _ _ h =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure h)
  have hm := vanishing_mesh s₀ hℓ
  have he : visit ν S p Q s₀ ℓ = atTop ⊓ comap (π ∘ Y) (𝓝 (π Q)) := by
    refine visit_eq_of_extract hc hi ?_
    intro a ha
    obtain ⟨k,μ,hk,hμ,_⟩ := probe_extract hν hS hp (hm.comp ha)
    exact ⟨k,μ,hk,hμ.1⟩
  rw [he] at ha
  obtain ⟨s,hs,t,ht,hst⟩ := eventually_inf.mp ha
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp ht
  obtain ⟨U,hUV,hU,hQ⟩ := mem_nhds_iff.mp hV
  obtain ⟨W,hW,hclosed,hWU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hQ)
  let r (n : ℕ) := if π (Y n) ∈ W then d n else 0
  refine ⟨r,?_,?_⟩
  · apply tendsto_of_subseq_tendsto
    intro a ha
    obtain ⟨k,μ,hk,hμ,_⟩ := probe_extract hν hS hp (hm.comp ha)
    have ht := ha.comp hk.tendsto_atTop
    have hY : Tendsto (Y ∘ a ∘ k) atTop (𝓝 μ) := hμ.1
    have hv : Tendsto (a ∘ k) atTop (visit ν S p μ s₀ ℓ) :=
      tendsto_inf.mpr ⟨ht,tendsto_comap_iff.mpr hY⟩
    refine ⟨k,?_⟩
    by_cases h : π μ ∈ W
    · have ha' : ∀ᶠ n in visit ν S p μ s₀ ℓ, P n := by
        have hY' : Tendsto Y (visit ν S p μ s₀ ℓ) (𝓝 μ) :=
          tendsto_iff_comap.mpr inf_le_right
        filter_upwards [mem_inf_of_left hs,
          ((hc.tendsto μ).comp hY').eventually (hU.mem_nhds (hWU h))] with n hn hy
        exact hst n ⟨hn,hsub (hUV hy)⟩
      have hcl : μ ∈ clusterLaws ν S p := ⟨mesh s₀ ℓ ∘ a ∘ k,hm.comp ht,hY⟩
      have hz := (hd μ hcl hv.neBot ha').comp hv
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.mp hz))
      intro n
      simp only [Function.comp_apply,r]
      split
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [((hc.tendsto μ).comp hY).eventually
        (hclosed.isOpen_compl.mem_nhds h)] with n hn
      exact (ite_eq_right hn).symm
  · rw [he]
    filter_upwards [mem_inf_of_right (preimage_mem_comap hW)] with n hn
    exact ite_eq_left hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
