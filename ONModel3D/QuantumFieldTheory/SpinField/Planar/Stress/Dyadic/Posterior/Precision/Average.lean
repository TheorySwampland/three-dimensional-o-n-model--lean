module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Parametric

/-! Averaging the rectangular identity over additional observations or plans. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω I J E : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I] [Fintype J] [MeasurableSpace E]
    {A : E → I → Ω → ℝ} {B : E → J → Ω → ℝ}

omit [CompactSpace Ω] in
theorem total_bound {U : I → Ω → ℝ} {V : J → Ω → ℝ} (μ : ProbabilityMeasure Ω)
    (hu : ∀ i, Continuous (U i)) (hv : ∀ j, Continuous (V j))
    {D F : ℝ} (hd : ∀ i x, |U i x| ≤ D) (hf : ∀ j x, |V j x| ≤ F) (h k : ℝ) :
    total μ U V h k ≤ Fintype.card I * (Fintype.card J * (2 * (D * F)) ^ 2) := by
  have hs := fun i => (continuous_two hu hv h k i).measurable
  have hp (i j) : cross μ (two U V h k) (U i) (V j) ≤ (2 * (D * F)) ^ 2 := by
    unfold cross
    refine (le_abs_self _).trans (abs_mean _ fun p => ?_)
    have hm := post_probability μ hs (report (two U V h k) p)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_covariance (post μ (two U V h k) (report (two U V h k) p)) (hd i) (hf j)) 2
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private def unitLaw : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Ioc]

private theorem rectangle {U : I → Ω → ℝ} {V : J → Ω → ℝ}
    (μ : ProbabilityMeasure Ω) (hu : ∀ i, Continuous (U i)) (hv : ∀ j, Continuous (V j)) :
    2 * information μ U V 1 1 =
      ∫ z, total μ U V z.1 z.2 ∂unitLaw.prod unitLaw := by
  have hc : Continuous fun z : ℝ × ℝ => total μ U V z.1 z.2 :=
    continuous_total μ hu hv continuous_fst continuous_snd
  have hi : Integrable (fun z : ℝ × ℝ => total μ U V z.1 z.2) (unitLaw.prod unitLaw) := by
    obtain ⟨D, hd⟩ := signal_bound hu
    obtain ⟨F, hf⟩ := signal_bound hv
    refine Integrable.of_bound hc.aestronglyMeasurable
      (Fintype.card I * (Fintype.card J * (2 * (D * F)) ^ 2)) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (total_nonneg _ _ _ _ _)]
    exact total_bound μ hu hv hd hf _ _
  rw [integral_total μ hu hv, integral_prod _ hi]
  simp only [unitLaw, intervalIntegral.integral_of_le zero_le_one]

theorem average_le_family (ρ : Measure E) [IsFiniteMeasure ρ] (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure)
    (hA : ∀ p i, Continuous (A p i)) (hB : ∀ p j, Continuous (B p j))
    (hmA : ∀ i, Measurable (fun x : E × Ω => A x.1 i x.2))
    (hmB : ∀ j, Measurable (fun x : E × Ω => B x.1 j x.2))
    (hdA : ∃ D : ℝ, ∀ p i x, |A p i x| ≤ D) (hdB : ∃ D : ℝ, ∀ p j x, |B p j x| ≤ D)
    {C : ℝ} (hC : ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ Set.Icc (0 : ℝ) 1,
      (∫ p, total (μ p) (A p) (B p) h k ∂ρ) ≤ C) :
    (∫ p, information (μ p) (A p) (B p) 1 1 ∂ρ) ≤ C / 2 := by
  let π := unitLaw.prod unitLaw
  let G (z : E × ℝ × ℝ) := total (μ z.1) (A z.1) (B z.1) z.2.1 z.2.2
  have hg : Measurable G :=
    measurable_total_family (E := E × ℝ × ℝ) (fun z => μ z.1) (hμ.comp measurable_fst)
      (A := fun z => A z.1) (B := fun z => B z.1)
      (fun i => (hmA i).comp (measurable_fst.fst.prodMk measurable_snd))
      (fun j => (hmB j).comp (measurable_fst.fst.prodMk measurable_snd))
      (h := fun z => z.2.1) (k := fun z => z.2.2) measurable_snd.fst measurable_snd.snd
  obtain ⟨D, hd⟩ := hdA
  obtain ⟨F, hf⟩ := hdB
  have hi : Integrable G (ρ.prod π) := by
    refine Integrable.of_bound hg.aestronglyMeasurable
      (Fintype.card I * (Fintype.card J * (2 * (D * F)) ^ 2)) (.of_forall fun z => ?_)
    unfold G
    rw [Real.norm_of_nonneg (total_nonneg _ _ _ _ _)]
    exact total_bound (μ z.1) (hA z.1) (hB z.1) (hd z.1) (hf z.1) _ _
  have ha : ∀ᵐ t ∂unitLaw, t ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hπ : ∀ᵐ z ∂π, z ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ha.mono fun _ ht => ha.mono fun _ hu => ⟨ht, hu⟩)
  rw [le_div_iff₀ zero_lt_two, mul_comm, ← integral_const_mul]
  simp_rw [fun p => rectangle (μ p) (hA p) (hB p)]
  change (∫ p, ∫ z, G (p,z) ∂π ∂ρ) ≤ C
  rw [← integral_prod G hi, integral_prod_symm G hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const C) ?_).trans_eq ?_
  · filter_upwards [hπ] with z hz
    exact hC z.1 (Set.Ioc_subset_Icc_self hz.1) z.2 (Set.Ioc_subset_Icc_self hz.2)
  rw [integral_const, probReal_univ, one_smul]

theorem average_le {U : I → Ω → ℝ} {V : J → Ω → ℝ}
    (ρ : Measure E) [IsFiniteMeasure ρ] (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure)
    (hA : ∀ i, Continuous (U i)) (hB : ∀ j, Continuous (V j))
    {C : ℝ} (hC : ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ Set.Icc (0 : ℝ) 1,
      (∫ p, total (μ p) U V h k ∂ρ) ≤ C) :
    (∫ p, information (μ p) U V 1 1 ∂ρ) ≤ C / 2 := by
  obtain ⟨D, hd⟩ := signal_bound hA
  obtain ⟨F, hf⟩ := signal_bound hB
  exact average_le_family ρ μ hμ (A := fun _ => U) (B := fun _ => V)
    (fun _ => hA) (fun _ => hB) (fun i => (hA i).measurable.comp measurable_snd)
    (fun j => (hB j).measurable.comp measurable_snd) ⟨D, fun _ => hd⟩ ⟨F, fun _ => hf⟩ hC

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
