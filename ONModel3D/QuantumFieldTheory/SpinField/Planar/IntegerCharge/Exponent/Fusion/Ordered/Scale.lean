module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distinct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green

/-! Normalize the outer pair to unit scale. The inner scale then
enters the four-point reading only through the ratio of the radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision Estimate
open Gram (physical f)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {H p s C B : ℝ} {P T : Pair}

theorem scale (h : Quad.Data ν S z μ Δ α) (hP : Shape H P) (hT : Shape H T)
    (hp : 0 < p) (hs : 0 < s) (hps : Gap H p s) :
    f (physical ν z) (p • P) (s • T) = fee Δ α p s * m ν z α (p/s) P T := by
  have hr := div_pos hp hs
  have hg : Gap H (p/s) 1 := by
    rw [Gap, ← mul_div_assoc, div_le_iff₀ hs, one_mul]
    exact hps
  have hc := apart (hP.scale hr) (show Shell H 1 T from hT) hg
  have he : value ν z (p • P) (s • T) = s ^ (-4*Δ) * value ν z ((p/s) • P) T := by
    simpa only [value, Prod.smul_fst, Prod.smul_snd, smul_smul, mul_div_cancel₀ p hs.ne']
      using Quad.scale h hc s hs
  rw [pair_value ν z (hP.scale hp) (hT.scale hs), he, fee, m, green, ← mul_assoc,
    mul_assoc _ ((p/s)^α), ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one,
    sq, ← Real.rpow_add hs]
  ring_nf

theorem value_fee (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C) (hB : Budget Δ α H C B)
    (hP : Shell H p P) (hT : Shell H s T) (hps : Gap H p s) :
    f (physical ν z) P T ≤ B * fee Δ α p s := by
  have hc := Ordered.clear hP hT hps
  have hr := cut_pos hP.base hT.pos
  have hΔ : 0 < Δ := by linarith only [h.lower]
  have hC := zero_le_one.trans hb.one
  have hw := Real.rpow_nonneg (div_nonneg (Quad.d_pos hP.sep).le hr.le) α
  have hk : 0 ≤ powerKernel Δ P.1 T.2 := Real.rpow_nonneg (hr.le.trans hc.2.1) _
  have hg := mul_le_mul (power_le hΔ hr hc.1) (power_le hΔ hr hc.2.1) hk (green_pos Δ hr).le
  rw [pair_value ν z hP hT, value]
  refine le_trans ?_ (hB.2.1 hP hT.pos)
  refine (hb.single hr (hP.inner hps) hc.1 hc.2.1).trans ?_
  refine (mul_le_mul_of_nonneg_left hg (mul_nonneg hC hw)).trans ?_
  rw [left, ← sq, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hC (by norm_num)) (sq_nonneg _)) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
