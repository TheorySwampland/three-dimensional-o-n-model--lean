module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Local integrals before and after averaging over one shoulder label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x : Ω → ℝ} {R a b : ℝ} {f : ℝ → ℝ}

/-- One time label, with the same distribution as in the averaged arm. -/
def shifted (ρ : Measure Ω) (x : Ω → ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ w, f (s + x w) ∂ρ

omit [IsProbabilityMeasure ρ] in
private theorem shift_bound (hR : ∀ᵐ w ∂ρ, |x w| ≤ R) (hf : Continuous f) (a b : ℝ) :
    ∃ C : ℝ, ∀ s ∈ Icc a b, ∀ᵐ w ∂ρ, ‖f (s + x w)‖ ≤ C := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := a - R) (b := b + R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun s hs => hR.mono fun w hw => hc _ ?_⟩
  exact ⟨by linarith only [hs.1, (abs_le.mp hw).1], add_le_add hs.2 (abs_le.mp hw).2⟩

theorem shifted_integrable (hx : Measurable x) (hR : ∀ᵐ w ∂ρ, |x w| ≤ R)
    (hf : Continuous f) (s : ℝ) : Integrable (fun w => f (s + x w)) ρ := by
  obtain ⟨C, hc⟩ := shift_bound hR hf s s
  exact Integrable.of_bound (hf.measurable.comp (measurable_const.add hx)).aestronglyMeasurable
    C (hc s ⟨le_rfl, le_rfl⟩)

theorem continuous_shifted (hx : Measurable x) (hR : ∀ᵐ w ∂ρ, |x w| ≤ R)
    (hf : Continuous f) : Continuous (shifted ρ x f) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  obtain ⟨C, hc⟩ := shift_bound hR hf (s - 1) (s + 1)
  have he : ∀ᶠ t in 𝓝 s, t ∈ Icc (s - 1) (s + 1) :=
    Icc_mem_nhds (sub_one_lt s) (lt_add_one s)
  exact continuousAt_of_dominated (F := fun t w => f (t + x w))
    (.of_forall fun t => (shifted_integrable hx hR hf t).1)
    (he.mono hc) (integrable_const C)
    (.of_forall fun _ => (hf.comp (continuous_id.add continuous_const)).continuousAt)

/-- Enlarging a time window by the support radius captures the full
unaveraged integral of any nonnegative profile. -/
theorem integral_le_shifted (hx : Measurable x) (hR : ∀ᵐ w ∂ρ, |x w| ≤ R)
    (hf : Continuous f) (hpos : ∀ s, 0 ≤ f s) (hab : a ≤ b) :
    (∫ s in a..b, f s) ≤ ∫ s in (a - R)..(b + R), shifted ρ x f s := by
  obtain ⟨w, hw⟩ := hR.exists
  have hR₀ := (abs_nonneg _).trans hw
  have hle : a - R ≤ b + R :=
    (sub_le_self _ hR₀).trans (hab.trans (le_add_of_nonneg_right hR₀))
  obtain ⟨C, hc⟩ := shift_bound hR hf (a - R) (b + R)
  let g s w := f (s + x w)
  let μ := volume.restrict (Ioc (a - R) (b + R))
  have hm : Measurable (Function.uncurry g) :=
    hf.measurable.comp (measurable_fst.add (hx.comp measurable_snd))
  have hi : Integrable (Function.uncurry g) (μ.prod ρ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hc _ (Ioc_subset_Icc_self hs)
  rw [intervalIntegral.integral_of_le hle]
  change _ ≤ ∫ s, ∫ v, g s v ∂ρ ∂μ
  rw [integral_integral_swap hi]
  have hlow : ∀ᵐ w ∂ρ, (∫ s in a..b, f s) ≤ ∫ s, g s w ∂μ := by
    filter_upwards [hR] with v hv
    rw [show (∫ s, g s v ∂μ) = ∫ s in (a - R)..(b + R), f (s + x v) from
      (intervalIntegral.integral_of_le hle).symm, intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith only [(abs_le.mp hv).2])
      hab (by linarith only [(abs_le.mp hv).1]) (.of_forall hpos) (hf.intervalIntegrable _ _)
  have hfinal : Integrable (fun v => ∫ s, g s v ∂μ) ρ := hi.integral_prod_right
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (integrable_const _) hfinal hlow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
