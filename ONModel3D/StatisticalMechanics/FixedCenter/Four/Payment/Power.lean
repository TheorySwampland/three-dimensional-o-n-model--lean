module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pay.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Limit
import Mathlib.Tactic

/-! Common power estimates for the finite-volume payments. The power of
the time step is smaller than the decay of the angular derivative error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Regime (b C L R Small)
open Four.Closure (power)

variable {β t : ℝ} (h : Small β t)
include h

theorem unit : t ≤ 1 := h.half.le.trans (by norm_num)

theorem center_nonneg : 0 ≤ C β t := zero_le_one.trans h.center

theorem center_time : b t * C β t ≤ 1 := by
  linarith only [h.window.hK8]

theorem time_le : t ≤ b t := by
  simpa only [Real.rpow_one,b] using Real.rpow_le_rpow_of_exponent_ge h.pos
    (unit h) (by norm_num : (0.00002:ℝ) ≤ 1)

theorem power_le {a : ℝ} (ha : power ≤ a) : t^a ≤ t^power :=
  Real.rpow_le_rpow_of_exponent_ge h.pos (unit h) ha

theorem small_le : t ≤ t^power := by
  simpa only [Real.rpow_one] using power_le h (by norm_num [power] : power ≤ 1)

theorem square_le : t^2 ≤ t^power :=
  (pow_le_of_le_one h.pos.le (unit h) (by norm_num : (2:ℕ) ≠ 0)).trans (small_le h)

theorem root_le : t / Real.sqrt (b t) ≤ t^power := by
  rw [Regime.sqrt_b h.pos]
  simpa only [Real.rpow_sub h.pos, Real.rpow_one] using
    power_le h (by norm_num [power] : power ≤ 1 - (0.00001:ℝ))

theorem floor_le : C β t ^ 2 * Word.floorSize t / b t ≤ t^power := by
  have hc : C β t ≤ t ^ (-0.00001:ℝ) := by linarith only [h.growth,center_nonneg h]
  unfold Word.floorSize b
  have ht := h.pos
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (center_nonneg h) hc 2) (by positivity)) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht, ← Real.rpow_sub ht]
  exact power_le h (by norm_num [power])

theorem err_eq : Pay.err t * (2 / b t) = 9216 * t ^ (0.00013:ℝ) := by
  rw [Pay.err,b,show (0.00013:ℝ) = 0.00015 - 0.00002 by norm_num, Real.rpow_sub h.pos]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
