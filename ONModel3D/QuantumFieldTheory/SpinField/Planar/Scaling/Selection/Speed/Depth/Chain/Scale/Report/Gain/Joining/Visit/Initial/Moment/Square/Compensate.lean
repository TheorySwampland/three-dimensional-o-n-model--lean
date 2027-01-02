module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Weight
import Mathlib.Tactic.FieldSimp

/-! After the change of measure the exterior density stays square integrable.
The compensated pairing is exactly the original mixed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square

open MeasureTheory Filter Network Network.Flow Finset Critical
open scoped Classical

variable {μ : FieldLaw 2} {H Z : Field 2 → ℝ}

def compensate (μ : FieldLaw 2) (H Z : Field 2 → ℝ) (ω : Field 2) :=
  (H ω * Z ω) / density μ H ω

theorem compensated (hH : Moments μ H) (hZ : MemLp Z 2 μ.toMeasure) :
    MemLp (compensate μ H Z) 2 (tilt hH).toMeasure := by
  have ht : AEStronglyMeasurable (compensate μ H Z) μ.toMeasure :=
    ((hH.square.aemeasurable.mul hZ.aemeasurable).div
      (density_square hH).aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq (ht.mono_ac (tilt_ac hH)),tilt_integrable]
  refine (hZ.integrable_sq.const_mul (mass μ H)).mono'
    ((density_square hH).aestronglyMeasurable.mul (ht.pow 2)) (.of_forall fun ω => ?_)
  have hd := density_pos hH ω
  have hm : mass μ H * density μ H ω = 1 + H ω ^ 2 := mul_div_cancel₀ _ (mass_pos hH).ne'
  change ‖density μ H ω * (compensate μ H Z ω)^2‖ ≤ mass μ H * (Z ω)^2
  rw [Real.norm_of_nonneg (mul_nonneg hd.le (sq_nonneg _))]
  calc
    _ = (H ω * Z ω)^2 / density μ H ω := by unfold compensate; field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ hd,mul_right_comm,hm,mul_pow,add_mul,one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)

theorem recover (hH : Moments μ H) (Z f : Field 2 → ℝ) :
    (∫ ω, f ω * compensate μ H Z ω ∂(tilt hH).toMeasure) =
      ∫ ω, f ω * (H ω * Z ω) ∂μ.toMeasure := by
  rw [tilt_integral]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [mul_left_comm,compensate,mul_div_cancel₀ _ (density_pos hH ω).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square
end
