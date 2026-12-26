module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Bump

/-! The mean square of translations, averaged on small balls, converges
to zero. This controls approximate identities and commutators together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Metric Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}

def oscillation (f : (ι → ℝ) → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  (∫ z in region ι n, (f (x-z) - f x)^2) / size ι n

theorem oscillation_nonneg (f : (ι → ℝ) → ℝ) (n : ℕ) (x : ι → ℝ) :
    0 ≤ oscillation f n x :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (size_pos ι n).le

private theorem integrable_product (hf : MemLp f 2) (hm : Measurable f) (n : ℕ) :
    Integrable (Function.uncurry fun z x : ι → ℝ => (f (x-z) - f x)^2)
      ((volume.restrict (region ι n)).prod volume) := by
  have hg : Measurable (Function.uncurry fun z x : ι → ℝ => (f (x-z) - f x)^2) :=
    ((hm.comp (measurable_snd.sub measurable_fst)).sub (hm.comp measurable_snd)).pow_const _
  refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_,?_⟩
  · exact ((hf.comp_measurePreserving (measurePreserving_sub_right _ z)).sub hf).integrable_sq
  · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact (translate_sq_continuous hf).continuousOn.integrableOn_compact (compact_region ι n)

theorem integrable_oscillation (hf : MemLp f 2) (hm : Measurable f) (n : ℕ) :
    Integrable (oscillation f n) :=
  (integrable_product hf hm n).integral_prod_right.div_const _

theorem oscillation_zero (hf : MemLp f 2) (hm : Measurable f) :
    Tendsto (fun n => ∫ x, oscillation f n x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (integral_nonneg (oscillation_nonneg f n)),fun b hb => ?_⟩
  obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp
    ((translate_sq_tendsto hf).eventually_lt_const (half_pos hb))
  filter_upwards [region_small ι hδ] with n hn
  unfold oscillation
  rw [integral_div, ← integral_integral_swap (integrable_product hf hm n)]
  have hi := (translate_sq_continuous hf).continuousOn.integrableOn_compact (μ := volume) (compact_region ι n)
  have hk := compact_region ι n
  have hj : IntegrableOn (fun _ => b/2) (region ι n) :=
    continuousOn_const.integrableOn_compact hk
  have he := setIntegral_mono_on hi hj hk.measurableSet fun z hz => (hg (hn hz)).le
  rw [setIntegral_const, smul_eq_mul] at he
  apply lt_of_le_of_lt _ (half_lt_self hb)
  rw [div_le_iff₀ (size_pos ι n), mul_comm]
  exact he

theorem square_kernel_le (hf : MemLp f 2) (n : ℕ) (x : ι → ℝ)
    {w : (ι → ℝ) → ℝ} (hw : Continuous w) {C : ℝ}
    (hb : ∀ z ∈ region ι n, |w z| ≤ C / size ι n)
    (hz : ∀ z ∉ region ι n, w z = 0) :
    (∫ z, (f (x-z) - f x) * w z)^2 ≤ C^2 * oscillation f n x := by
  have hk := compact_region ι n
  have hv := size_pos ι n
  have : IsFiniteMeasure (volume.restrict (region ι n)) := isFiniteMeasure_restrict.mpr
    hk.measure_lt_top.ne
  have ht : MemLp (fun z => f (x-z) - f x) 2 (volume.restrict (region ι n)) :=
    ((hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).mono_measure
      Measure.restrict_le_self).sub (memLp_const _)
  have hu : MemLp w 2 (volume.restrict (region ι n)) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
      ((hw.pow 2).continuousOn.integrableOn_compact hk)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := region ι n)
    (fun z h => by rw [hz z h, mul_zero])]
  refine (sq_integral_mul_le ht hu).trans ?_
  have he := setIntegral_mono_on hu.integrable_sq
    (show IntegrableOn (fun _ => (C/size ι n)^2) (region ι n) from integrable_const _)
    hk.measurableSet fun z h => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb z h) 2
  rw [setIntegral_const, smul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (integral_nonneg (fun _ => sq_nonneg _))).trans_eq ?_
  unfold oscillation
  change _ * (size ι n * _) = _
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
