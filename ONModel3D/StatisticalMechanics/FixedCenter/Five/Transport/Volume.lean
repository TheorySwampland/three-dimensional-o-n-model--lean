module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Density
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Jacobian

/-! Real-valued densities and their transformation by an injective change of variables
on a full-measure set. The target law need not have a continuous or positive density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set
open scoped ENNReal

section Density

variable {E : Type*} [MeasureSpace E] {μ : Measure E}

/-- The real-valued density with respect to the ambient volume. -/
def volumeDensity (μ : Measure E) (x : E) : ℝ := (μ.rnDeriv volume x).toReal

theorem volumeDensity_nonneg (μ : Measure E) (x : E) : 0 ≤ volumeDensity μ x :=
  ENNReal.toReal_nonneg

theorem measurable_volumeDensity (μ : Measure E) : Measurable (volumeDensity μ) :=
  (μ.measurable_rnDeriv volume).ennreal_toReal

theorem integrable_volumeDensity (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (volumeDensity μ) volume := by
  rw [← integrableOn_univ]
  exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ univ)

variable [SigmaFinite μ] [SigmaFinite (volume : Measure E)]

theorem ae_volumeDensity_pos (hμ : μ ≪ volume) : ∀ᵐ x ∂μ, 0 < volumeDensity μ x := by
  filter_upwards [Measure.rnDeriv_pos hμ, hμ.ae_le (μ.rnDeriv_lt_top volume)] with x hx hx'
  exact ENNReal.toReal_pos hx.ne' hx'.ne

theorem volumeDensity_eq (hμ : μ ≪ volume) :
    volume.withDensity (fun x => ENNReal.ofReal (volumeDensity μ x)) = μ := by
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq μ volume hμ)
  filter_upwards [μ.rnDeriv_lt_top volume] with x hx
  exact ENNReal.ofReal_toReal hx.ne

theorem volumeDensity_integral (hμ : μ ≪ volume) (S : Set E) :
    (∫ x in S, volumeDensity μ x) = μ.real S :=
  Measure.setIntegral_toReal_rnDeriv hμ S

end Density

theorem HasDensity.ae_volumeDensity_eq {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    {p : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (hp : HasDensity K p μ) (hK : IsCompact K) :
    ∀ᵐ x ∂μ, volumeDensity μ x = p x := by
  apply hp.absolutelyContinuous_restrict.ae_le
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_volumeDensity μ).integrableOn
    (hp.continuousOn.integrableOn_compact hK) ?_
  intro A hA _
  rw [Measure.restrict_restrict hA, volumeDensity_integral hp.absolutelyContinuous,
    hp.real (hA.inter hK.measurableSet) inter_subset_right]

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {μ : Measure E} {S : Set E} {T : E → E} {D : E → E →L[ℝ] E}

/-- A nonsingular derivative on a full-measure domain suffices for absolute
continuity of the image. -/
theorem map_ac_of_det_ne_zero (hμ : μ ≪ volume)
    (hS : MeasurableSet S) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (hm : Measurable T) (hi : InjOn T S) (hd : ∀ x ∈ S, HasFDerivWithinAt T (D x) S x)
    (hdet : ∀ x ∈ S, (D x).det ≠ 0) : μ.map T ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  let B := T ⁻¹' A ∩ S
  have hB : MeasurableSet B := (hm hA).inter hS
  have hd' (x : E) (hx : x ∈ B) : HasFDerivWithinAt T (D x) B x :=
    (hd x hx.2).mono inter_subset_right
  have hvol : volume (T '' B) = 0 := measure_mono_null
    (image_subset_iff.mpr inter_subset_left) h0
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hB hd' (hi.mono inter_subset_right)] at hvol
  have hz := (lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin volume hB hd')).mp hvol
  have hempty : ∀ᵐ x ∂volume.restrict B, False := by
    filter_upwards [ae_restrict_mem hB, hz] with x hx he
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hdet x hx.2))).ne' he
  have hn : volume B = 0 := by simpa [ae_iff] using hempty
  rw [Measure.map_apply hm hA]
  calc
    _ = μ.restrict S (T ⁻¹' A) := by rw [Measure.restrict_eq_self_of_ae_mem ha]
    _ = 0 := by rw [Measure.restrict_apply (hm hA)]; exact hμ hn

theorem volumeDensity_change [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    (hS : MeasurableSet S) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (hm : Measurable T) (hi : InjOn T S) (hd : ∀ x ∈ S, HasFDerivWithinAt T (D x) S x)
    (hdet : ∀ x ∈ S, (D x).det ≠ 0) :
    ∀ᵐ x ∂μ, volumeDensity μ x = |(D x).det| * volumeDensity (μ.map T) (T x) := by
  have hac := map_ac_of_det_ne_zero hμ hS ha hm hi hd hdet
  have he : μ ≪ volume.restrict S := by
    have h := hμ.restrict S
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  apply he.ae_le
  have ht := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd hi
    (volumeDensity (μ.map T))).mp (integrable_volumeDensity _).integrableOn
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_volumeDensity μ).integrableOn ht ?_
  intro A hA _
  have hB := hA.inter hS
  have hd' (x : E) (hx : x ∈ A ∩ S) : HasFDerivWithinAt T (D x) (A ∩ S) x :=
    (hd x hx.2).mono inter_subset_right
  have hmeas := measurable_image_of_fderivWithin hB hd' (hi.mono inter_subset_right)
  have hv := integral_image_eq_integral_abs_det_fderiv_smul volume hB hd' (hi.mono inter_subset_right)
    (volumeDensity (μ.map T))
  simp only [smul_eq_mul] at hv
  rw [Measure.restrict_restrict hA, volumeDensity_integral hμ, ← hv,
    volumeDensity_integral hac, measureReal_def, measureReal_def, Measure.map_apply hm hmeas]
  congr 1
  calc
    _ = μ.restrict S (T ⁻¹' (T '' (A ∩ S))) := by
      rw [Measure.restrict_apply (hm hmeas), hi.preimage_image_inter inter_subset_right]
    _ = _ := by rw [Measure.restrict_eq_self_of_ae_mem ha]

end Map

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
