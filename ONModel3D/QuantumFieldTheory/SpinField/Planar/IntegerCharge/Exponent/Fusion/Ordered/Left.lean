module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! The left four-point cost is uniform over the shell. The aperture
changes both the propagator cutoff and the width ratio by factors
independent of the two radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision Estimate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α H C : ℝ}

theorem left_fee (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C) (hH : 1 ≤ H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p s : ℝ} {P : Pair}, Shell H p P → 0 < s →
      left Δ α C (cut H s) P ≤ B * fee Δ α p s := by
  let B := 4*C * ((2*H)^(2*Δ))^2 * (spread H)^α
  refine ⟨max 1 B,le_max_left ..,?_⟩
  intro p s P hP hs
  have hr := cut_pos hH hs
  have hw : width P / cut H s ≤ spread H * (p/s) := by
    refine (div_le_div_of_nonneg_right hP.width hr.le).trans_eq ?_
    rw [cut,div_div_eq_mul_div,spread]
    ring
  have hp := Real.rpow_le_rpow (div_nonneg (Quad.d_nonneg P.1 P.2) hr.le) hw h.pos.le
  have hC := zero_lt_one.trans_le hb.one
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ B) (fee_pos Δ α hP.pos hs).le)
  unfold left
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*C * (green Δ (cut H s))^2)).trans_eq ?_
  rw [cut_green Δ hH hs, Real.mul_rpow (zero_le_one.trans (spread_one hH)) (div_pos hP.pos hs).le]
  unfold B fee
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
