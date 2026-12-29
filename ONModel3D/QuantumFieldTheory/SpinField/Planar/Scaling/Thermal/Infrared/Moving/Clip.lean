module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition

/-! The square error of clipping vanishes for a square-integrable continuous field reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open Stress.Fixed.Construction.Trim (clip clip_error excess)

theorem clip_price {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |x - clip T x| ≤ x^2 / T := by
  rw [clip_error hT.le, excess]
  split
  · rename_i h
    rw [mul_one, mul_one, le_div_iff₀ hT, ← sq_abs, sq]
    exact mul_le_mul (sub_le_self _ hT.le) h.le hT.le (abs_nonneg _)
  rw [mul_zero, mul_zero, sub_zero]
  exact div_nonneg (sq_nonneg _) hT.le

theorem clip_sq {μ : FieldLaw 2} {X : Field 2 → ℝ} (hx : Continuous X)
    (hi : Integrable (fun ω => X ω ^ 2) μ.toMeasure) :
    Tendsto (fun T : ℝ => ∫ ω, (clip T (X ω) - X ω)^2 ∂μ.toMeasure) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => ∫ ω, (clip T (X ω) - X ω)^2 ∂μ.toMeasure)
      atTop (𝓝 (∫ _ : Field 2, (0 : ℝ) ∂μ.toMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => X ω ^ 2)
      (Eventually.of_forall fun T => ?_) ?_ hi ?_
    · exact (((continuous_const.min (continuous_const.max hx)).sub hx).pow 2).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_sub_comm,
        clip_error hT, ← sq_abs (X ω)]
      refine pow_le_pow_left₀ (by rw [← clip_error hT]; exact abs_nonneg _) ?_ _
      rw [excess]
      split
      · simpa using sub_le_self |X ω| hT
      simp
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |X ω|] with T hT
      rw [clip, max_eq_right (abs_le.mp hT).1, min_eq_right (abs_le.mp hT).2]
      simp
  rwa [integral_zero] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
