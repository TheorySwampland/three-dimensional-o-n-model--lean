module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameters of the nested-box argument

The fourth root of the logarithmic threshold sets the strip width.
The number of steps has exponent `β / (1 + β)` in this variable,
where `β` is the strict gain for one edge strip.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

/-- Exponent in the fourth-root variable. -/
def power (β : ℝ) := β / (1 + β)

variable {β c C D κ x : ℝ}

theorem power_pos (hβ : 0 < β) : 0 < power β := by
  unfold power
  positivity

theorem power_lt_one (hβ : 0 < β) : power β < 1 := by
  rw [power, div_lt_one (by positivity)]
  linarith

theorem choose_cost (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C) :
    ∃ D κ : ℝ, 1 ≤ D ∧ C + 1 ≤ c * D ^ 2 ∧
      0 < κ ∧ κ ≤ 1 ∧ C * 16 * (32 * D) ^ β * κ ^ (1 + β) ≤ 1 / 2 := by
  let D := max 1 ((C + 1) / c)
  have hD : 1 ≤ D := le_max_left _ _
  have hD' := zero_lt_one.trans_le hD
  let U := C * 16 * (32 * D) ^ β
  have hU : 0 < U := by unfold U; positivity
  let κ := min 1 ((1 / 2) / U)
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ' : κ ≤ 1 := min_le_left _ _
  refine ⟨D, κ, hD, ?_, hκ, hκ', ?_⟩
  · have he := (div_le_iff₀ hc).mp (show (C + 1) / c ≤ D from le_max_right _ _)
    rw [mul_comm] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hD]) hc.le)
  · have he : κ ^ (1 + β) ≤ κ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hκ hκ' (le_add_of_nonneg_right hβ.le : 1 ≤ 1 + β)
    rw [mul_comm]
    exact (le_div_iff₀ hU).mp (he.trans (min_le_right _ _))

/-- Conditions on a sufficiently large fourth root of the threshold. -/
structure Large (β D κ : ℝ) (J : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  width : (J : ℝ) ≤ x
  length : 1 ≤ κ * x ^ power β
  separation : 32 * D * J ≤ x ^ (1 - power β)

theorem eventually_large (hβ : 0 < β) (hκ : 0 < κ) (D : ℝ) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop, Large β D κ J x := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (J : ℝ),
    ((tendsto_rpow_atTop (power_pos hβ)).const_mul_atTop hκ).eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr (power_lt_one hβ))).eventually_ge_atTop (32 * D * J)]
    with x h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩

theorem Large.steps {J r : ℕ} (hx : Large β D κ J x) (hβ : 0 < β)
    (hκ : κ ≤ 1) (hr : x ^ 4 ≤ (r : ℝ)) :
    ∃ N : ℕ, 1 ≤ N ∧ 8 * N ≤ r ∧ κ / 2 * x ^ power β ≤ N ∧
      (N : ℝ) ≤ κ * x ^ power β ∧ 32 * D * J * N ≤ x := by
  let N := ⌊κ * x ^ power β⌋₊
  have hx₁ : 1 ≤ x := by linarith only [hx.two]
  have hu : (N : ℝ) ≤ κ * x ^ power β := Nat.floor_le (zero_le_one.trans hx.length)
  have hn := hu.trans (mul_le_of_le_one_left
    (Real.rpow_nonneg (zero_le_one.trans hx₁) _) hκ)
  refine ⟨N, (Nat.one_le_floor_iff _).mpr hx.length, ?_, ?_, hu, ?_⟩
  · have hn' : (N : ℝ) ≤ x := hn.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx₁ (power_lt_one hβ).le)
    have he := pow_le_pow_left₀ (by norm_num) hx.two 3
    have hx' : 0 < x := zero_lt_one.trans_le hx₁
    have ht : (8 : ℝ) * N ≤ r := by
      linarith only [hr, hn', mul_le_mul_of_nonneg_right he hx'.le]
    exact_mod_cast ht
  · linarith only [Nat.div_two_lt_floor hx.length]
  · have hx' := zero_lt_one.trans_le hx₁
    refine (mul_le_mul hx.separation hn (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx', sub_add_cancel, Real.rpow_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
