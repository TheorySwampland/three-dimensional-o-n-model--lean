module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Rest
import Mathlib.Tactic

/-! Both coefficients multiplying gains vanish. Their sum can be made
smaller than the fixed slack before the volume and scale are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Filter
open scoped Topology
open Regime (b C L Small)
open Five.Closure (p slack)

def decay (t : ℝ) := 9216 * t ^ (0.00013:ℝ)

def coefficient (β P t : ℝ) :=
  p * (Real.pi / 2) * (2^36 * decay t + 2^34 * P * ratio β t)

theorem decay_zero : Tendsto decay (𝓝[>] 0) (𝓝 0) := by
  have he := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.00013)).const_mul 9216
  rw [mul_zero] at he
  exact he

theorem coefficient_zero (β P : ℝ) : Tendsto (coefficient β P) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (ratio β) (𝓝[>] 0) (𝓝 0) := Regime.ratio_zero β
  have he := ((decay_zero.const_mul (2^36)).add (hr.const_mul (2^34 * P))).const_mul
    (p * (Real.pi / 2))
  simp only [mul_zero,add_zero] at he
  exact he

theorem eventual_coefficient (β P : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, decay t ≤ 1 ∧ ratio β t ≤ 1 ∧ coefficient β P t ≤ slack := by
  have hr : Tendsto (ratio β) (𝓝[>] 0) (𝓝 0) := Regime.ratio_zero β
  have hs : 0 < slack := by norm_num [slack]
  filter_upwards [decay_zero.eventually_lt_const one_pos,hr.eventually_lt_const one_pos,
    (coefficient_zero β P).eventually_lt_const hs] with t hd hL he
  exact ⟨hd.le,hL.le,he.le⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
