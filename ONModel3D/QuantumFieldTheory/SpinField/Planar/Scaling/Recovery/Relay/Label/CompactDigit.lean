module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.FrozenLaw
import Mathlib.Topology.UniformSpace.HeineCantor

/-! At each fixed lattice, a continuous joint density admits a common
digit resolution that works for every label and output partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Filter MeasureTheory

variable {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    [CompactSpace X] [CompactSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Z] [Nonempty Z]
    {ρ : Measure X} {η : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    {f : X × Z → ℝ}

theorem fine_digit_conditioning (hf : Continuous f) (hf₀ : ∀ q, 0 ≤ f q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {C K I : Type*}
      [Fintype C] [mC : MeasurableSpace C] [MeasurableSingletonClass C]
      [Fintype K] [mK : MeasurableSpace K] [MeasurableSingletonClass K]
      [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
      {c : Z → C} {a : C → X → K} {g : X → I} {F : I → X × Z → ℝ},
      Measurable c → (∀ z z', c z = c z' → dist z z' < δ) →
      (∀ j, Measurable (a j)) → Measurable g → Nonempty I →
      (∀ i, Measurable (F i)) → (∀ i q, 0 ≤ F i q ∧ F i q ≤ 1) →
      let μ := (ρ.prod η).withDensity (fun q => ENNReal.ofReal (f q))
      let L := MeasurableSpace.comap (fun q : X × Z => (a (c q.2) q.1,q.2)) inferInstance
      let L' := MeasurableSpace.comap (fun q : X × Z => (a (c q.2) q.1,c q.2)) (mK.prod mC)
      letI : MeasurableSpace (X × Z) := Prod.instMeasurableSpace
      |(∫ q, centered (m := Prod.instMeasurableSpace) μ L' (F (g q.1)) q ∂μ) -
        ∫ q, centered (m := Prod.instMeasurableSpace) μ L (F (g q.1)) q ∂μ| ≤ ε := by
  obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/4) (by positivity)
  obtain ⟨R,hR⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  refine ⟨δ,hδ,?_⟩
  intro C K I _ _ _ _ _ _ _ _ _ c a g F hc hDiam ha hg hI hFm hFb
  classical
  let z₀ (j : C) : Z := if h : ∃ z, c z = j then h.choose else Classical.arbitrary Z
  let w (j : C) (x : X) := f (x,z₀ j)
  have hzw (z : Z) : c (z₀ (c z)) = c z := by
    have h : ∃ y, c y = c z := ⟨z,rfl⟩
    unfold z₀
    rw [dite_eq_left h]
    exact h.choose_spec
  have hW (j : C) : Measurable (w j) :=
    hf.measurable.comp (measurable_id.prodMk measurable_const)
  have hcut (q : X × Z) : |f q - w (c q.2) q.1| ≤ ε/4 := by
    have hz := hDiam q.2 (z₀ (c q.2)) (hzw _).symm
    have hd : dist q (q.1,z₀ (c q.2)) < δ := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨hδ,hz⟩
    exact (by simpa only [Real.dist_eq] using hδf hd : |f q - w (c q.2) q.1| < ε/4).le
  have hin : Integrable f (ρ.prod η) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbound (q : X × Z) : f q ≤ R := hR ⟨q,Set.mem_univ _,rfl⟩
  obtain ⟨fallback⟩ := hI
  refine (frozen_conditioning hc ha hg hW (fun j x => hf₀ (x,z₀ j))
    (fun j x => hbound (x,z₀ j)) fallback hf.measurable hf₀ hin hFm hFb).trans ?_
  have he : (∫ q, |f q - w (c q.2) q.1| ∂ρ.prod η) ≤ ε/4 :=
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) (.of_forall hcut)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
