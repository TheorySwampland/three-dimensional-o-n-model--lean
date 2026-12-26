module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one narrow pair with two independent lower distance bounds.
Only the first mediator endpoint needs to belong to the near shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Quad (d)
open Gram (f)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q T U : Pair} {H C s t r R : ℝ}

theorem left_mixed (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) {u v : Point 2} (hu : u ∈ ends T)
    (hr : s ≤ r) (hv : r ≤ d P.1 v) :
    cap Δ s * f (padded ν z) P (u,v) < cap Δ r * left Δ α C s P := by
  have hs := hz.pos
  have hr' := hs.trans_le hr
  have hΔ : 0 < Δ := by linarith only [h.lower]
  have hu' := (hz.near u hu).1
  have hk : 0 ≤ powerKernel Δ P.1 v := Real.rpow_nonneg (hr'.le.trans hv) _
  have hp := mul_le_mul (power_le hΔ hs hu') (power_le hΔ hr' hv) hk (green_pos Δ hs).le
  have hC := zero_le_one.trans hb.one
  have hw := Real.rpow_nonneg (div_nonneg hz.width_pos.le hs.le) α
  have hF : f (padded ν z) P (u,v) ≤ C * (width P / s)^α * (green Δ s * green Δ r) :=
    (hb.single hs hz.small hu' (hr.trans hv)).trans
      (mul_le_mul_of_nonneg_left hp (mul_nonneg hC hw))
  have hs' : 0 < cap Δ s := mul_pos zero_lt_two (green_pos Δ hs)
  have hr'' : 0 < cap Δ r := mul_pos zero_lt_two (green_pos Δ hr')
  calc
    _ ≤ cap Δ s * (C * (width P / s)^α * (green Δ s * green Δ r)) :=
      mul_le_mul_of_nonneg_left hF hs'.le
    _ = cap Δ r * left Δ α C s P / 4 := by unfold cap left; ring
    _ < _ := by linarith only [mul_pos hr'' (left_pos h hb hz)]

theorem left_close (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) : f (padded ν z) P T < left Δ α C s P := by
  have hs : 0 < cap Δ s := mul_pos zero_lt_two (green_pos Δ hz.pos)
  exact (mul_lt_mul_iff_right₀ hs).mp (left_mixed h hb hz (u := T.1) (v := T.2)
    (by simp [ends]) le_rfl (hz.near T.2 (by simp [ends])).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
