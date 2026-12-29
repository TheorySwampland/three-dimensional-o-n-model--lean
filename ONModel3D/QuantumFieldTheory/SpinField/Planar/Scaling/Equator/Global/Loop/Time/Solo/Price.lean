module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The angular derivative uses one of the two copies of the work.
The retained weight pays the two shoulder estimates and leaves a
positive part of the angular signal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open Real

theorem prices {p ε C D Q X E W Z U V F A : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hX : X ≤ D) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hU : U ≤ C * (8*p*ε^(1/8:ℝ)*(1+E) + 10000*p*Z + ε^(1/12:ℝ)*Z))
    (hV : V ≤ C * (8*p*ε^(1/8:ℝ)*(1+E) + 10000*p*Z + ε^(1/12:ℝ)*Z))
    (hF : π*(Q-X-ε*X-4*U) + 2*π*W ≤ F)
    (hA : A ≤ 128*π*W + 16*π*V) :
    π*(Q - (50000*C+1)*(p+ε^(1/12:ℝ))*Z - X) + π*W + p*Z -
      π*(D+40*C)*ε^(1/8:ℝ)*(1+E) ≤ F - 1/128*A := by
  have he8 : 0 ≤ ε^(1/8:ℝ) := by positivity
  have he12 : 0 ≤ ε^(1/12:ℝ) := by positivity
  have hε : ε ≤ ε^(1/8:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge he he'
      (show (1:ℝ)/8 ≤ 1 by norm_num)
  have hx : ε*X ≤ D*ε^(1/8:ℝ)*(1+E) := by
    rw [mul_comm D]
    exact (mul_le_mul_of_nonneg_left hX he.le).trans
      ((mul_le_mul_of_nonneg_right hε hD).trans
        (le_mul_of_one_le_right (by positivity) (by linarith)))
  have h₁ := mul_le_mul_of_nonneg_left hp'
    (show 0 ≤ π*C*ε^(1/8:ℝ)*(1+E) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith only [pi_gt_three])
    (mul_nonneg hp.le hZ)
  linarith only [hF,hA,mul_le_mul_of_nonneg_left hU pi_pos.le,
    mul_le_mul_of_nonneg_left hV pi_pos.le,mul_le_mul_of_nonneg_left hx pi_pos.le,h₁,h₂,
    show 0 ≤ π*C*ε^(1/8:ℝ)*(1+E) by positivity,show 0 ≤ π*C*p*Z by positivity,
    show 0 ≤ π*C*ε^(1/12:ℝ)*Z by positivity,show 0 ≤ π*ε^(1/12:ℝ)*Z by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
