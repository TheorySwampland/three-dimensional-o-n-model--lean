module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Remainder
import Mathlib.Tactic

/-! Quadratic errors for a Gaussian reading and the chart Jacobian. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Real

def noiseSlope (b d σ A z : ℝ) : ℝ :=
  logSpeedSlope b d z - (radius b d z - A) * speed b d z / σ ^ 2

def noiseRate (b d σ A z : ℝ) : ℝ :=
  2 * scale b ^ 2 + (1 / 2 + scale b * |radius b d z - A|) / σ ^ 2

variable {b d : ℝ}

theorem noiseRate_nonneg (hb : 0 < b) (d σ A z : ℝ) : 0 ≤ noiseRate b d σ A z := by
  have h := scale_pos hb
  unfold noiseRate
  positivity

theorem gaussian_square_le (hb : 0 < b) (hd : 0 < d) (A z p : ℝ) :
    (radius b d (z + p) - A) ^ 2 - (radius b d z - A) ^ 2 ≤
      2 * (radius b d z - A) * speed b d z * p +
        (1 + 2 * scale b * |radius b d z - A|) * p ^ 2 := by
  have hu := mul_le_mul_of_nonneg_left (radius_taylor_le hb hd z p)
    (abs_nonneg (radius b d z - A))
  rw [← abs_mul] at hu
  linarith only [(le_abs_self _).trans hu, sq_le_sq.mpr (radius_sub_le hb hd z p)]

theorem noise_tangent (hb : 0 < b) (hd : 0 < d) (σ A z p : ℝ) :
    noiseSlope b d σ A z * p - noiseRate b d σ A z * p ^ 2 ≤
      noise b d σ A (z + p) - noise b d σ A z := by
  have hs := div_le_div_of_nonneg_right (gaussian_square_le hb hd A z p)
    (by positivity : 0 ≤ 2 * σ ^ 2)
  have ht := (log_speed hb hd).tangent z p
  unfold noise noiseSlope noiseRate
  linear_combination ht + hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
