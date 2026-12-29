module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded initial ray and a power-decaying tail give an integrable
primitive with quantitative control of the cutoff error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s δ C : ℝ} {V : ℝ → E}

private theorem tail_estimate (hs : 0 < s) (hδ : 0 < δ)
    (hV : ContinuousOn V (Ici 0))
    (hfar : ∀ r, s ≤ r → ‖V r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r)
    {R : ℝ} (hR : s ≤ R) :
    IntegrableOn V (Ioi R) ∧
      ‖∫ r in Ioi R, V r‖ ≤ C * δ⁻¹ * (s^3)⁻¹ * (s/R)^δ := by
  let K := C * (s^3)⁻¹ * s^δ
  have hR0 : 0 < R := hs.trans_le hR
  have hp : -δ - 1 < -1 := by linarith
  have hK : IntegrableOn (fun r => K * r^(-δ-1)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt hp hR0).const_mul K
  have ha : ∀ᵐ r ∂(volume.restrict (Ioi R)), ‖V r‖ ≤ K * r^(-δ-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hR0.trans hr
    refine (hfar r (hR.trans hr.le)).trans_eq ?_
    rw [Real.div_rpow hs.le hr0.le, Real.rpow_sub_one hr0.ne', Real.rpow_neg hr0.le]
    simp only [K, div_eq_mul_inv]
    ring
  have hm : AEStronglyMeasurable V (volume.restrict (Ioi R)) :=
    (hV.mono fun r hr => (hR0.trans hr).le).aestronglyMeasurable measurableSet_Ioi
  refine ⟨hK.mono' hm ha, (norm_integral_le_of_norm_le hK ha).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hR0,
    show -δ-1+1 = -δ by ring, Real.rpow_neg hR0.le, Real.div_rpow hs.le hR0.le]
  simp only [K, div_eq_mul_inv]
  ring

theorem primitive_tail (hs : 0 < s) (hδ : 0 < δ) (hV : ContinuousOn V (Ici 0))
    (hfar : ∀ r, s ≤ r → ‖V r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r)
    {R : ℝ} (hR : s ≤ R) :
    ‖∫ r in Ioi R, V r‖ ≤ C * δ⁻¹ * (s^3)⁻¹ * (s/R)^δ :=
  (tail_estimate hs hδ hV hfar hR).2

theorem primitive_integrable (hs : 0 < s) (hδ : 0 < δ) (hV : ContinuousOn V (Ici 0))
    (hfar : ∀ r, s ≤ r → ‖V r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r) :
    IntegrableOn V (Ioi 0) := by
  have h₁ : IntegrableOn V (Icc 0 s) :=
    (hV.mono (show Icc 0 s ⊆ Ici 0 from fun _ hr => hr.1)).integrableOn_Icc
  have h₂ := (tail_estimate hs hδ hV hfar le_rfl).1
  rw [← Ioc_union_Ioi_eq_Ioi hs.le]
  exact (h₁.mono_set Ioc_subset_Icc_self).union h₂

theorem primitive_bound (hs : 0 < s) (hδ : 0 < δ) (hV : ContinuousOn V (Ici 0))
    (hnear : ∀ r, 0 ≤ r → r ≤ s → ‖V r‖ ≤ C * (s^4)⁻¹)
    (hfar : ∀ r, s ≤ r → ‖V r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r) :
    ‖∫ r in Ioi 0, V r‖ ≤ C * (1 + δ⁻¹) * (s^3)⁻¹ := by
  have hi := primitive_integrable hs hδ hV hfar
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs.le))
  have hnear' : ‖∫ r in (0:ℝ)..s, V r‖ ≤ C * (s^3)⁻¹ := by
    rw [intervalIntegral.integral_of_le hs.le]
    have hvol : volume (Ioc 0 s) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    refine (norm_setIntegral_le_of_norm_le_const hvol (fun r hr => hnear r hr.1.le hr.2)).trans_eq ?_
    rw [Real.volume_real_Ioc_of_le hs.le, sub_zero]
    field_simp
  have htail := primitive_tail hs hδ hV hfar (R := s) le_rfl
  rw [div_self hs.ne', Real.one_rpow, mul_one] at htail
  rw [← hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hnear' htail).trans_eq (by ring))

theorem primitive_truncate_bound (hs : 0 < s) (hδ : 0 < δ)
    (hV : ContinuousOn V (Ici 0))
    (hfar : ∀ r, s ≤ r → ‖V r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r)
    {R : ℝ} (hR : s ≤ R) :
    ‖(∫ r in Ioi 0, V r) - ∫ r in (0:ℝ)..R, V r‖ ≤
      C * δ⁻¹ * (s^3)⁻¹ * (s/R)^δ := by
  have hi := primitive_integrable hs hδ hV hfar
  rw [← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (hs.le.trans hR))), add_sub_cancel_left]
  exact primitive_tail hs hδ hV hfar hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
