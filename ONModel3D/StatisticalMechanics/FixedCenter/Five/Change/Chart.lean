module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Area
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Measure
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition

/-! Change of variables on the box of physical coordinates at fixed readings.
The density in the unbounded coordinates is known up to a constant independent
of the point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Coordinate Transport

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-- Apply the correction in unbounded coordinates and evaluate the observable
in physical coordinates. -/
def transform (b : ℝ) (d : E) (T : E → E) (H U : E → ℝ) (w : E) : ℝ :=
  shifted T H (U ∘ decode b d) (encode b d w)

variable {b k : ℝ} {d : ι → ℝ} {μ : Measure (ι → ℝ)}
  {p H U : (ι → ℝ) → ℝ} {T : (ι → ℝ) → ι → ℝ}

theorem Motion.measurable_transform (h : Motion T) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hH : Measurable H) (hU : Measurable U) : Measurable (transform b d T H U) :=
  (h.measurable_shifted hH (hU.comp (continuous_decode hb hd).measurable)).comp
    (measurable_encode _ _)

theorem box_ae (d : E) : box d =ᵐ[volume] Icc 0 d := by
  have he : box d = univ.pi (fun i => Ioo ((0:E) i) (d i)) := by
    ext x
    simp only [mem_box, mem_pi, mem_univ, true_implies, Pi.zero_apply]
  rw [he, volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

variable [DecidableEq ι]

theorem lintegral_chart (hb : 0 < b) (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hk : 0 ≤ k) (hH : ∀ z, Coordinate.weight b d z * p (decode b d z) = k * Real.exp (H z))
    (F : E → ENNReal) :
    (∫⁻ w, F w ∂μ) = ENNReal.ofReal k *
      ∫⁻ z, ENNReal.ofReal (Real.exp (H z)) * F (decode b d z) := by
  rw [hp.eq, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (hp.continuousOn.aemeasurable measurableSet_Icc).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← Measure.restrict_congr_set (box_ae d),
    lintegral_decode hb hd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (weight_pos hb hd z).le,
    hH, ENNReal.ofReal_mul hk, mul_assoc]

/-- Conditional exponential change of variables at fixed readings. -/
theorem Motion.lintegral_transform (h : Motion T) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp : HasDensity (Icc 0 d) p μ) (hk : 0 ≤ k)
    (hH : ∀ z, Coordinate.weight b d z * p (decode b d z) = k * Real.exp (H z))
    (U : E → ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (transform b d T H U w)) ∂μ) ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (U w)) ∂μ := by
  rw [lintegral_chart hb hd hp hk hH, lintegral_chart hb hd hp hk hH]
  simp only [transform, encode_decode hb hd]
  exact mul_le_mul_right (h.lintegral H (U ∘ decode b d)) _

theorem Motion.integral_transform (h : Motion T) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp : HasDensity (Icc 0 d) p μ) (hk : 0 ≤ k)
    (hH : ∀ z, Coordinate.weight b d z * p (decode b d z) = k * Real.exp (H z))
    (hm : Measurable H) (hU : Measurable U) (hi : Integrable (fun w => Real.exp (U w)) μ) :
    Integrable (fun w => Real.exp (transform b d T H U w)) μ ∧
      (∫ w, Real.exp (transform b d T H U w) ∂μ) ≤ ∫ w, Real.exp (U w) ∂μ := by
  have h1 := h.lintegral_transform hb hd hp hk hH U
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h1
  have h2 : Integrable (fun w => Real.exp (transform b d T H U w)) μ :=
    ⟨(h.measurable_transform hb hd hm hU).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr
        (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)] at h1
  exact ⟨h2, h1⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
