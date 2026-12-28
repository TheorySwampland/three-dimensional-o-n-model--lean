module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The normalized angular law for a pair of diamond tips. Its
expectation and integrability are exactly the angular comparison
conventions, and every interior neighborhood has positive mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set UniqueCFT.Geometry.Cone
open scoped Topology Real ENNReal

def angle : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun c => ENNReal.ofReal (weight c)⁻¹)

private theorem measurable_weight : Measurable (fun c => ENNReal.ofReal (weight c)⁻¹) := by
  unfold weight
  fun_prop

private theorem weight_inv_nonneg (c : ℝ) : 0 ≤ (weight c)⁻¹ := by
  unfold weight
  positivity

theorem integral_angle (f : ℝ → ℝ) : (∫ c, f c ∂angle) = average f := by
  rw [angle, integral_withDensity_eq_integral_toReal_smul measurable_weight
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), average]
  simp only [ENNReal.toReal_ofReal (weight_inv_nonneg _), smul_eq_mul, div_eq_inv_mul]

theorem integrable_angle {f : ℝ → ℝ} :
    Integrable f angle ↔ IntegrableOn (fun c => f c / weight c) (Ioo 0 1) := by
  rw [angle, integrable_withDensity_iff_integrable_smul' measurable_weight
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_inv_nonneg _), smul_eq_mul, div_eq_inv_mul, IntegrableOn]

instance : IsProbabilityMeasure angle := by
  have ha : (∫ _ : ℝ, (1 : ℝ) ∂angle) = 1 := by
    rw [integral_angle]
    simpa only [average, weight, zero_div, add_zero] using
      (average_affine (t := 1) one_pos 1 0).2
  rw [integral_const, smul_eq_mul, mul_one] at ha
  exact isProbabilityMeasure_iff_real.mpr ha

theorem interior : ∀ᵐ c ∂angle, c ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem dominated : volume.restrict (Ioo (0 : ℝ) 1) ≪ angle := by
  refine withDensity_absolutelyContinuous' measurable_weight.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with c hc
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (weight_pos hc))).ne'

theorem angle_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {A : Set ℝ} (ha : A ∈ 𝓝 c) :
    0 < angle A := by
  refine pos_of_ne_zero fun hz => ?_
  have he := dominated hz
  rw [Measure.restrict_apply' measurableSet_Ioo] at he
  exact (volume.measure_pos_of_mem_nhds (inter_mem ha (isOpen_Ioo.mem_nhds hc))).ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
