module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Interpolation

/-! Integrability of the logarithmic density and the entropy comparison
along a transport segment, including change to a positive reference density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set
open Real (log one_sub_inv_le_log_of_pos log_div)
open scoped ENNReal

section Bound

variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)] {ρ : Measure E}
  [IsFiniteMeasure ρ] {K : Set E}

/-- The negative part of the logarithm causes no loss on a domain of finite volume. -/
theorem integrable_inv_volumeDensity (hρ : ρ ≪ volume) (hK : MeasurableSet K)
    (hv : volume K ≠ ∞) (ha : ∀ᵐ x ∂ρ, x ∈ K) :
    Integrable (fun x => (volumeDensity ρ x)⁻¹) ρ := by
  let f := fun x => (volumeDensity ρ x)⁻¹
  have hi : Integrable (K.indicator f) ρ := by
    rw [← integrable_toReal_rnDeriv_mul_iff hρ]
    have h : Integrable (K.indicator fun _ => (1 : ℝ)) volume :=
      (integrable_indicator_iff hK).mpr (integrableOn_const hv)
    refine h.mono' ((measurable_volumeDensity ρ).mul
      ((measurable_volumeDensity ρ).inv.indicator hK)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖volumeDensity ρ x * K.indicator f x‖ ≤ _
    by_cases hx : x ∈ K
    · by_cases he : volumeDensity ρ x = 0
      · simp [hx, he]
      · simp [hx, f, mul_inv_cancel₀ he]
    · simp [hx]
  exact hi.congr (ha.mono fun _ hx => indicator_of_mem hx _)

end Bound

variable {ι : Type*} [Fintype ι] {a d : ι → ℝ} {c : ℝ → ℝ} {s : ℝ}
  {p q m : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem integrable_on_box [IsFiniteMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Icc a d)
    {f : E → ℝ} (hf : ContinuousOn f (Icc a d)) : Integrable f μ := by
  have h : IntegrableOn f (Icc a d) μ := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at h

theorem HasDensity.integrable_log [IsFiniteMeasure μ] (hp : HasDensity (Icc a d) p μ) :
    Integrable (fun x => log (p x)) μ :=
  integrable_on_box (hp.ae_mem measurableSet_Icc)
    (hp.continuousOn.log fun x hx => (hp.pos x hx).ne')

variable [DecidableEq ι] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Regular.integrable_log (hr : Regular (Icc a d) c π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) (hc : Smooth c)
    (ho : IsOptimal μ ν (cost c) π) (hs : s ∈ Icc 0 1) :
    Integrable (fun w => log (volumeDensity (π.map (point s)) w)) (π.map (point s)) := by
  have hπ := ho.toIsPlan
  have := hπ.probability
  let ρ := π.map (point s)
  have hL := (hπ.integrable_fst hp.integrable_log).const_mul (1 - s)
  have hR := (hπ.integrable_snd hq.integrable_log).const_mul s
  have hI := integrable_inv_volumeDensity (hr.segment hp hq hc ho hs).1 measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne (hπ.ae_point_mem hp hq hs)
  have hW := (continuous_point (ι := ι) s).measurable
  rw [integrable_map_measure (measurable_volumeDensity ρ).log.aestronglyMeasurable hW.aemeasurable]
  refine ((hL.add hR).norm.add (hI.comp_measurable hW)).mono'
    (((measurable_volumeDensity ρ).log.comp hW).aestronglyMeasurable) ?_
  filter_upwards [hr.log_volumeDensity_le hp hq hc ho hs] with z hz
  let b := (1 - s) * log (p z.1) + s * log (q z.2)
  let r := volumeDensity ρ (point s z)
  change ‖log r‖ ≤ ‖b‖ + r⁻¹
  have hu : log r ≤ b := hz.2
  have ht : 0 < r := hz.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [one_sub_inv_le_log_of_pos ht, abs_nonneg b]
  · exact (hu.trans (le_abs_self _)).trans (le_add_of_nonneg_right (inv_nonneg.mpr ht.le))

/-- The conditional entropy comparison with a continuous positive reference.
The reference may be unnormalized. -/
theorem Regular.entropy_le (hr : Regular (Icc a d) c π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) (hc : Smooth c)
    (ho : IsOptimal μ ν (cost c) π) (hs : s ∈ Icc 0 1)
    (hm : ContinuousOn m (Icc a d)) (hm' : ∀ x ∈ Icc a d, 0 < m x) :
    let ρ := π.map (point s)
    Integrable (fun w => log (volumeDensity ρ w / m w)) ρ ∧
    (∫ w, log (volumeDensity ρ w / m w) ∂ρ) ≤
      ∫ z, (1 - s) * log (p z.1) + s * log (q z.2) - log (m (point s z)) ∂π := by
  have hπ := ho.toIsPlan
  have := hπ.probability
  let ρ := π.map (point s)
  have ha := hπ.ae_point_mem hp hq hs
  have hb := ae_volumeDensity_pos (hr.segment hp hq hc ho hs).1
  have hi := integrable_on_box ha (hm.log fun x hx => (hm' x hx).ne')
  have hrho : Integrable (fun w => log (volumeDensity ρ w / m w)) ρ := by
    apply ((hr.integrable_log hp hq hc ho hs).sub hi).congr
    filter_upwards [ha, hb] with w hw hw'
    exact (log_div hw'.ne' (hm' w hw).ne').symm
  refine ⟨hrho, ?_⟩
  have hw := (continuous_point (ι := ι) s).measurable
  have hL := (hπ.integrable_fst hp.integrable_log).const_mul (1 - s)
  have hR := (hπ.integrable_snd hq.integrable_log).const_mul s
  rw [integral_map hw.aemeasurable hrho.aestronglyMeasurable]
  apply integral_mono_ae (hrho.comp_measurable hw) ((hL.add hR).sub (hi.comp_measurable hw))
  filter_upwards [hr.log_volumeDensity_le hp hq hc ho hs, ae_of_ae_map hw.aemeasurable ha]
    with z hz hz'
  change log (volumeDensity ρ (point s z) / m (point s z)) ≤ _
  rw [log_div hz.1.ne' (hm' _ hz').ne']
  exact sub_le_sub_right hz.2 _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
