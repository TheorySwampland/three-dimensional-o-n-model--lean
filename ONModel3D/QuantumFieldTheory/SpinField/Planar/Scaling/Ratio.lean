module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Comparison of two weak limits in variable units. As in IsingI.Units,
the unit second moment rules out escape to infinity. Hausdorffness of
the law space identifies the joint law for every finite cluster value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory
open scoped Topology

theorem map_smul_map_smul (μ : FieldLaw 2) (a b : ℝ) :
    (μ.map (fun ω => a • ω)).map (fun ω => b • ω) = μ.map (fun ω => (b * a) • ω) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul b).measurable (continuous_const_smul a).measurable]
  simp only [Function.comp_def, smul_smul]

theorem second_map_smul (μ : FieldLaw 2) (a : ℝ) (f : SpinTest 2) :
    (∫ ω, (ω f) ^ 2 ∂(μ.map (fun ω => a • ω)).toMeasure) =
      a ^ 2 * (∫ ω, (ω f) ^ 2 ∂μ.toMeasure) := by
  simpa only [mixedMoment, Fin.prod_const] using
    mixedMoment_map_smul μ a (fun _ : Fin 2 => f)

variable {X Y : ℕ → FieldLaw 2} {η μ : FieldLaw 2} {r : ℕ → ℝ} {f : SpinTest 2}

/-- Inverting any sequence of multipliers escaping to infinity forces
the reference limit to be concentrated at zero. Thus the multipliers
have a bounded subsequence, and a nonzero limit excludes a zero multiplier. -/
private theorem ratio_cluster (hx : Tendsto X atTop (𝓝 η)) (hy : Tendsto Y atTop (𝓝 μ))
    (hn : η.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hv : (∫ ω, (ω f) ^ 2 ∂μ.toMeasure) = 1)
    (h : ∀ᶠ j in atTop, 0 < r j ∧ X j = (Y j).map (fun ω => r j • ω)) :
    ∃ c : Spacing, η = μ.map (fun ω => c.val • ω) ∧
      ∃ k : ℕ → ℕ, Tendsto (r ∘ k) atTop (𝓝 c.val) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hb : ¬ Tendsto r atTop atTop := by
    intro hr
    have hz : μ = η.map (fun ω => (0 : ℝ) • ω) := by
      refine tendsto_nhds_unique_of_eventuallyEq hy (tendsto_map_smul hx hr.inv_tendsto_atTop) ?_
      filter_upwards [h] with j hj
      rw [hj.2, Pi.inv_apply, map_smul_map_smul, inv_mul_cancel₀ hj.1.ne']
      simp only [one_smul]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
    rw [hz, second_map_smul] at hv
    norm_num at hv
  rw [tendsto_atTop] at hb
  obtain ⟨B, hB⟩ := not_forall.mp hb
  have hcompact : ∃ᶠ j in atTop, r j ∈ Set.Icc 0 B :=
    ((not_eventually.mp hB).and_eventually h).mono
      fun _ hj => ⟨hj.2.1.le, (lt_of_not_ge hj.1).le⟩
  obtain ⟨c, hc, k, hk, hr⟩ := isCompact_Icc.tendsto_subseq' hcompact
  have he : η = μ.map (fun ω => c • ω) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hx.comp hk.tendsto_atTop)
      (tendsto_map_smul (hy.comp hk.tendsto_atTop) hr) ?_
    filter_upwards [hk.tendsto_atTop.eventually h] with j hj using hj.2
  have hp : 0 < c := by
    refine lt_of_le_of_ne hc.1 fun hz => hn ?_
    rw [he, ← hz, ProbabilityMeasure.toMeasure_map]
    simp only [zero_smul, Measure.map_const, measure_univ, one_smul]
  exact ⟨⟨c, hp⟩, he, k, hr⟩

/-- A nonzero weak limit in competing units determines the unique positive
ratio on the original sequence, without moment hypotheses on that sequence. -/
theorem ratio_limit (hx : Tendsto X atTop (𝓝 η)) (hy : Tendsto Y atTop (𝓝 μ))
    (hn : η.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hv : (∫ ω, (ω f) ^ 2 ∂μ.toMeasure) = 1)
    (h : ∀ᶠ j in atTop, 0 < r j ∧ X j = (Y j).map (fun ω => r j • ω)) :
    ∃ c : Spacing, Tendsto r atTop (𝓝 c.val) ∧
      (∀ b : Spacing, η = μ.map (fun ω => b.val • ω) ↔ b = c) := by
  obtain ⟨c, hc, _⟩ := ratio_cluster hx hy hn hv h
  have hu (b : Spacing) : η = μ.map (fun ω => b.val • ω) ↔ b = c := by
    refine ⟨fun hb => Subtype.ext ?_, fun he => he.symm ▸ hc⟩
    have hs := congrArg (fun ρ : FieldLaw 2 => Real.sqrt (∫ ω, (ω f) ^ 2 ∂ρ.toMeasure))
      (hb.symm.trans hc)
    simpa only [second_map_smul, hv, mul_one, Real.sqrt_sq b.property.le,
      Real.sqrt_sq c.property.le] using hs
  refine ⟨c, tendsto_of_subseq_tendsto fun k hk => ?_, hu⟩
  obtain ⟨b, hb, l, hl⟩ := ratio_cluster (r := r ∘ k) (hx.comp hk) (hy.comp hk)
    hn hv (hk.eventually h)
  exact ⟨l, (hu b).mp hb ▸ hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
