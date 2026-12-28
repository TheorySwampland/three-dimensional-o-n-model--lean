module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bounds
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Noise

/-! Integrability of log densities and posterior quadratic statistics at every amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem compact_bound (hX : Continuous X) : ∃ D : ℝ, ∀ x, |X x| ≤ D := by
  obtain ⟨D, hd⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  exact ⟨D, fun x => by simpa only [Real.norm_eq_abs] using hd x (Set.mem_univ x)⟩

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem signal_bound (hS : ∀ i, Continuous (S i)) : ∃ D : ℝ, ∀ i x, |S i x| ≤ D := by
  choose C hC using fun i => compact_bound (hS i)
  refine ⟨∑ i, |C i|, fun i x => (hC i x).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

private theorem log_bound (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    {D : ℝ} (hd : ∀ i x, |S i x| ≤ D) (p : Sample Ω K) :
    |logOutput μ S p| ≤ |Real.log (normalizer K)| +
      ((∑ i, p.2 i ^ 2) + Fintype.card K * (2 * D) ^ 2) := by
  let W := relative S p.1
  have hc (i) : Continuous (W i) := (hS i).sub continuous_const
  have hi (i) : Integrable (fun x => W i x ^ 2) μ.toMeasure :=
    ((hc i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu (i) : (∫ x, W i x ^ 2 ∂μ.toMeasure) ≤ (2 * D) ^ 2 := by
    have hp (x) : W i x ^ 2 ≤ (2 * D) ^ 2 := by
      apply sq_le_sq.mpr
      refine le_trans ?_ (le_abs_self _)
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hd i x) (hd i p.1))
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hi i) (integrable_const _) hp
  have hm := fun i => (hc i).measurable
  have hl := evidence_lower hm hi hu p.2
  have hp := evidence_pos μ hm p.2
  have h₁ : (∫ x, likelihood W p.2 x ∂μ.toMeasure) ≤ 1 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_likelihood μ hm p.2) (integrable_const _)
        (likelihood_le_one W p.2)
  rw [logOutput_eq μ (fun i => (hS i).measurable)]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonpos (Real.log_nonpos hp.le h₁), neg_le]
  change -_ ≤ Real.log (∫ x, likelihood W p.2 x ∂μ.toMeasure)
  rw [← Real.exp_le_exp, Real.exp_log hp]
  exact hl

theorem integrable_logOutput (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i)) :
    Integrable (logOutput μ S) (μ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := signal_bound hS
  have hi : Integrable (fun ξ : K → ℝ => ∑ i, ξ i ^ 2) (Heat.noise K) :=
    integrable_finsetSum _ fun i _ => Heat.integrable_noise_sq i
  have h := (integrable_const |Real.log (normalizer K)|).add ((hi.comp_snd μ.toMeasure).add
    (integrable_const (Fintype.card K * (2 * D) ^ 2)))
  exact h.mono' (measurable_logOutput μ (fun i => (hS i).measurable)).aestronglyMeasurable
    (.of_forall fun p => (Real.norm_eq_abs _).trans_le (log_bound μ hS hd p))

theorem integrable_gain (μ : ProbabilityMeasure Ω)
    (hS : ∀ i, Continuous (S i)) (hX : Continuous X) :
    Integrable (gain μ S X) (μ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := compact_bound hX
  have hs := fun i => (hS i).measurable
  refine Integrable.of_bound (measurable_gain μ hs hX.measurable).aestronglyMeasurable
    (2 * D * D + D ^ 2) (.of_forall fun p => ?_)
  have hp := post_probability μ hs (report S p)
  have hm : |mean μ S X p| ≤ D := abs_mean (post μ S (report S p)) hd
  have h₀ := (abs_nonneg _).trans hm
  rw [Real.norm_eq_abs, gain]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow]
  have hx := hd p.1
  gcongr

theorem integrable_cov (μ : ProbabilityMeasure Ω)
    (hS : ∀ i, Continuous (S i)) (hX : Continuous X) (hY : Continuous Y) :
    Integrable (cov μ S X Y) (μ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := compact_bound hX
  obtain ⟨B, hb⟩ := compact_bound hY
  have hs := fun i => (hS i).measurable
  refine Integrable.of_bound
    (measurable_cov μ hs hX.measurable hY.measurable).aestronglyMeasurable
    (2 * (D * B)) (.of_forall fun p => ?_)
  have hp := post_probability μ hs (report S p)
  exact (Real.norm_eq_abs _).trans_le (abs_covariance (post μ S (report S p)) hd hb)

theorem integrable_cov_product (μ : ProbabilityMeasure Ω) {Z : Ω → ℝ}
    (hS : ∀ i, Continuous (S i)) (hX : Continuous X) (hY : Continuous Y) (hZ : Continuous Z) :
    Integrable (fun p => cov μ S X Y p * cov μ S X Z p) (μ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := compact_bound hX
  obtain ⟨B, hb⟩ := compact_bound hZ
  have hs := fun i => (hS i).measurable
  refine (integrable_cov μ hS hX hY).mul_bdd (c := 2 * (D * B))
    (measurable_cov μ hs hX.measurable hZ.measurable).aestronglyMeasurable
    (.of_forall fun p => ?_)
  have hp := post_probability μ hs (report S p)
  exact (Real.norm_eq_abs _).trans_le (abs_covariance (post μ S (report S p)) hd hb)

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
