module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone

/-! A direct pairing of the two exterior pairs carries both narrow
widths. Split the inner width at the first scale and use the larger
mediator radius for the remaining factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Gram (f)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q T U : Pair} {H C s t R : ℝ}

private theorem width_split (ha : 0 < α) (hz : Zone H s t R P Q T U) :
    (width P / R)^α ≤ (width P / s)^α * (2*H*t/R)^α := by
  have hst : s ≤ 2*H*t :=
    hz.order.trans (le_mul_of_one_le_left hz.middle.le (one_le_mul_of_one_le_of_one_le
      one_le_two hz.scale))
  have hp := div_nonneg hz.width_pos.le hz.pos.le
  rw [← Real.mul_rpow hp (div_nonneg (hz.pos.le.trans hst) hz.remote.le), ← mul_div_assoc]
  apply Real.rpow_le_rpow (div_nonneg hz.width_pos.le hz.remote.le) _ ha.le
  apply div_le_div_of_nonneg_right _ hz.remote.le
  exact (div_mul_cancel₀ _ hz.pos.ne').symm.le.trans (mul_le_mul_of_nonneg_left hst hp)

theorem direct (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) :
    (cap Δ s)^2 * f (padded ν z) P Q ≤ left Δ α C s P * right Δ α C H t R Q := by
  have hC := zero_lt_one.trans_le hb.one
  have hQ := Real.rpow_nonneg (div_nonneg hz.far_pos.le hz.remote.le) α
  have hH := zero_lt_one.trans_le hz.scale
  have ht := hz.middle
  have hR := hz.remote
  have he := (hb.double hz.remote hz.cross).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (width_split h.pos hz) (mul_nonneg hC.le (sq_nonneg _))) hQ)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg (cap Δ s))).trans ?_
  calc
    _ = left Δ α C s P * ((green Δ R)^2 * (width Q/R)^α * (2*H*t/R)^α) := by
      unfold cap left
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (left_pos h hb hz).le
      unfold right
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hb.one])) hQ) (by positivity)

theorem price (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) :
    Gram.Price (cap Δ s) (cap Δ t) (cap Δ R) (ratio Δ H)
      (left Δ α C s P) (right Δ α C H t R Q) := by
  have hH := zero_lt_one.trans_le hz.scale
  exact ⟨mul_pos zero_lt_two (green_pos Δ hz.pos), mul_pos zero_lt_two (green_pos Δ hz.middle),
    mul_pos zero_lt_two (green_pos Δ hz.remote), by unfold ratio; positivity,
    left_pos h hb hz, right_pos h hb hz,
    mul_le_mul_of_nonneg_left (green_anti (by linarith only [h.lower]) hz.pos hz.order) zero_le_two⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
