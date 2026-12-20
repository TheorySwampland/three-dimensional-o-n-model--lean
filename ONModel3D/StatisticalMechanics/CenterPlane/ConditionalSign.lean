module

public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

/-! Passing squares of observed tests through the conditional expectation,
center-plane/short.md, lines 56–61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory Filter
open scoped Topology

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsFiniteMeasure μ] {U : Set Site}

private theorem integral_keep_nonneg (Z : C(SpinConfiguration N, ℝ))
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn F U → 0 ≤ ∫ σ, (F σ)^2 * Z σ ∂μ)
    (τ : SpinConfiguration N) {K : Set (SpinConfiguration N)} (hK : IsClosed K) :
    0 ≤ ∫ σ in keep U τ ⁻¹' K, Z σ ∂μ := by
  let F (n : ℕ) : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => (hK.apprSeq n (keep U τ σ) : ℝ),
      NNReal.continuous_coe.comp ((hK.apprSeq n).continuous.comp (keep U τ).continuous)⟩
  have hpos (n : ℕ) : 0 ≤ ∫ σ, (F n σ)^2 * Z σ ∂μ := by
    apply h
    intro σ ξ he
    change (hK.apprSeq n (keep U τ σ) : ℝ) = (hK.apprSeq n (keep U τ ξ) : ℝ)
    rw [dependsOn_keep U τ he]
  rw [← integral_indicator ((keep U τ).continuous.measurable hK.measurableSet)]
  refine ge_of_tendsto (f := fun n : ℕ => ∫ σ, (F n σ)^2 * Z σ ∂μ)
    (x := atTop) ?_ (Eventually.of_forall hpos)
  apply tendsto_integral_of_dominated_convergence (fun σ => ‖Z σ‖)
    (fun n => (((F n).continuous.pow 2).mul Z.continuous).aestronglyMeasurable)
    (Z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).norm
  · intro n
    filter_upwards with σ
    have h0 : 0 ≤ F n σ := (hK.apprSeq n (keep U τ σ)).property
    have h1 : F n σ ≤ 1 := HasOuterApproxClosed.apprSeq_apply_le_one hK n _
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)
  · filter_upwards with σ
    have ht := NNReal.continuous_coe.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hK) (keep U τ σ))
    change Tendsto (fun n => F n σ) atTop
      (𝓝 ((K.indicator (fun _ => 1) (keep U τ σ) : NNReal) : ℝ)) at ht
    by_cases hs : keep U τ σ ∈ K
    · simpa [hs] using (ht.pow 2).mul_const (Z σ)
    · simpa [hs] using (ht.pow 2).mul_const (Z σ)

theorem condExp_nonneg_of_squares (Z : C(SpinConfiguration N, ℝ))
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn F U → 0 ≤ ∫ σ, (F σ)^2 * Z σ ∂μ) :
    ∀ᵐ σ ∂μ, 0 ≤ (μ[⇑Z | observed N U]) σ := by
  let f := μ[⇑Z | observed N U]
  have hf : Measurable[observed N U] f := stronglyMeasurable_condExp.measurable
  have hf' : Integrable f μ := integrable_condExp
  have hneg : MeasurableSet {σ | f σ < 0} :=
    measurableSet_lt (hf.mono (observed_le N U) le_rfl) measurable_const
  change ∀ᵐ σ ∂μ, 0 ≤ f σ
  rw [ae_iff]
  simp only [not_le]
  by_contra hn
  obtain ⟨K, hsub, hK, hpos⟩ := hneg.exists_lt_isCompact (pos_iff_ne_zero.mpr hn)
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let S := keep U τ ⁻¹' (keep U τ '' K)
  have hc := (hK.image (keep U τ).continuous).isClosed
  have hm : MeasurableSet[observed N U] S :=
    measurable_observed (keep U τ).continuous.measurable (dependsOn_keep U τ) hc.measurableSet
  have hlt (σ) (hσ : σ ∈ S) : f σ < 0 := by
    obtain ⟨ξ, hξ, he⟩ := hσ
    have hd := dependsOn_of_observed hf
    have heq (η) : f (keep U τ η) = f η := hd (fun _ hx => keep_mem τ η hx)
    rw [← heq σ, ← he, heq ξ]
    exact hsub hξ
  have hbad : 0 < ∫ σ in S, -f σ ∂μ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf'.neg.integrableOn).mpr ?_
    · filter_upwards [ae_restrict_mem (observed_le N U S hm)] with σ hσ
      exact (neg_pos.mpr (hlt σ hσ)).le
    · exact hpos.trans_le (measure_mono fun σ hσ => by
        have hs : σ ∈ S := ⟨σ, hσ, rfl⟩
        exact ⟨(neg_pos.mpr (hlt σ hs)).ne', hs⟩)
  rw [integral_neg, neg_pos] at hbad
  have hgood : 0 ≤ ∫ σ in S, f σ ∂μ := by
    rw [show f = μ[⇑Z | observed N U] from rfl, setIntegral_condExp (observed_le N U)
      (Z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hm]
    exact integral_keep_nonneg Z h τ hc
  exact hbad.not_ge hgood

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
