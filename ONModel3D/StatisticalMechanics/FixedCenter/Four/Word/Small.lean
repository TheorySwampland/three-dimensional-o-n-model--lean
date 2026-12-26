module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Ready

/-! Separation of powers for the two scalar entropy tests and their absorption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open Filter
open scoped Topology

structure Small (t : ℝ) : Prop where
  pos : 0 < t
  unit : t ≤ 1
  room : 96 * t ^ (0.000025 : ℝ) ≤ 1

theorem eventually_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), Small t := by
  have h := (Five.Schedule.pow_zero (by norm_num : (0 : ℝ) < 0.000025)).const_mul 96
  rw [mul_zero] at h
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one),
    h.eventually_le_const zero_lt_one] with t ht h₁ h₂
  exact ⟨ht, h₁, h₂⟩

variable {t K : ℝ} (h : Small t)
include h

theorem Small.tilt_pos : 0 < tiltSize t := Real.rpow_pos_of_pos h.pos _

theorem Small.multiplier_pos : 0 < multiplier t := Real.rpow_pos_of_pos h.pos _

theorem Small.floor_pos : 0 < floorSize t := Real.rpow_pos_of_pos h.pos _

theorem Small.floor_le : floorSize t ≤ 1 :=
  Real.rpow_le_one h.pos.le h.unit (by norm_num)

theorem Small.tilt_le : tiltSize t ≤ multiplier t * floorSize t ^ 2 := by
  rw [multiplier, floorSize, ← Real.rpow_mul_natCast h.pos.le, ← Real.rpow_add h.pos]
  exact Real.rpow_le_rpow_of_exponent_ge h.pos h.unit (by norm_num)

theorem Small.payment_le : 72 * multiplier t ≤ t ^ (0.00015 : ℝ) := by
  have hp := Real.rpow_pos_of_pos h.pos (0.00015 : ℝ)
  have he := mul_le_mul_of_nonneg_right h.room hp.le
  rw [one_mul, mul_assoc, ← Real.rpow_add h.pos,
    show (0.000025 + 0.00015 : ℝ) = 0.000175 by norm_num] at he
  exact (mul_le_mul_of_nonneg_right (by norm_num : (72 : ℝ) ≤ 96) h.multiplier_pos.le).trans he

def price (t K : ℝ) := tiltSize t * K ^ 2 / multiplier t

theorem Small.price_nonneg (K : ℝ) : 0 ≤ price t K :=
  div_nonneg (mul_nonneg h.tilt_pos.le (sq_nonneg _)) h.multiplier_pos.le

theorem Small.absorb (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00005 : ℝ)) :
    96 * price t K * t ^ (-1.4992 : ℝ) ≤ 1 := by
  have h₁ := pow_le_pow_left₀ (zero_le_one.trans hK) hK' 2
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ h.tilt_pos.le) h.multiplier_pos.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0 : ℝ) ≤ 96)) (Real.rpow_pos_of_pos h.pos _).le).trans ?_
  rw [tiltSize, multiplier, ← Real.rpow_mul_natCast h.pos.le, ← Real.rpow_add h.pos,
    ← Real.rpow_sub h.pos, mul_assoc, ← Real.rpow_add h.pos]
  refine le_trans ?_ h.room
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge h.pos h.unit (by norm_num)) (by norm_num)

theorem Small.normalize : t ^ 2 = tiltSize t * t ^ (0.5005 : ℝ) := by
  rw [tiltSize, ← Real.rpow_add h.pos, ← Real.rpow_natCast t 2]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
