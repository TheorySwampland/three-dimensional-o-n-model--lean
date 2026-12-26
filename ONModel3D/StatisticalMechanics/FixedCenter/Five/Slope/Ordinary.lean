module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Slice
import Mathlib.Tactic.Positivity

/-! Unshifted one-site partition functions are normalized at zero radius.
A degree bound controls the value at 2 exp(1) uniformly in the other radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Real Set
open Moderate.Coupling (tableSum)

local notation "U" => Set.Icc (0 : ℝ) 1

def majorant (D : ℝ) := exp (D ^ 2 / 2 * (2 * exp 1))

def ceiling (D : ℝ) := 16 * majorant D ^ 4

theorem majorant_ge (D : ℝ) : 1 ≤ majorant D := one_le_exp (by positivity)

theorem ceiling_ge {c D : ℝ} {n : ℕ} (hc : c ≤ 16) (hn : n ≤ 4) :
    c * majorant D ^ n ≤ ceiling D :=
  mul_le_mul hc (pow_le_pow_right₀ (majorant_ge D) hn)
    (pow_nonneg (zero_le_one.trans (majorant_ge D)) _) (by norm_num)

theorem majorant_pow_le (D : ℝ) {n : ℕ} (hn : n ≤ 4) :
    majorant D ^ n ≤ ceiling D := by
  simpa only [one_mul] using ceiling_ge (D := D) (by norm_num : (1:ℝ) ≤ 16) hn

theorem majorant_le (D : ℝ) : majorant D ≤ ceiling D := by
  simpa only [pow_one] using majorant_pow_le D (by decide : 1 ≤ 4)

theorem one_le_ceiling (D : ℝ) : 1 ≤ ceiling D := (majorant_ge D).trans (majorant_le D)

namespace Slice

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (S : Slice V E)
  {w : V → ℝ}

/-- Unshifted first-layer partition normalized by its constant coefficient. -/
def den (w : V → ℝ) (r : ℝ) : ℝ := (S.part 0 w 0)⁻¹ * S.part 0 w r

theorem den_zero (w : V → ℝ) : S.den w 0 = 1 :=
  inv_mul_cancel₀ (S.part_pos _ _ _).ne'

theorem den_pos (w : V → ℝ) (r : ℝ) : 0 < S.den w r :=
  mul_pos (inv_pos.mpr (S.part_pos _ _ _)) (S.part_pos _ _ _)

theorem den_regular (hw : w ∈ Icc 0 S.d) :
    Regular (S.den w) (fun r => S.grad 0 w r * S.den w r) :=
  S.regular_scaled 0 hw _

theorem den_expansion (hw : w ∈ Icc 0 S.d) :
    Expansion (S.series 0 w (S.part 0 w 0)⁻¹) (S.den w) (fun r => S.grad 0 w r * S.den w r) :=
  S.expansion 0 hw (inv_pos.mpr (S.part_pos _ _ _)).le

theorem den_sum (hw : w ∈ Icc 0 S.d) : HasSum
    (fun n => S.series 0 w (S.part 0 w 0)⁻¹ n * (2 * exp 1) ^ n) (S.den w (2 * exp 1)) :=
  S.series_sum 0 hw _ (by positivity)

theorem den_test (hw : w ∈ Icc 0 S.d) : S.den w (2 * exp 1) ≤ majorant S.D := by
  have hi : S.d S.i * (2 * exp 1) ≤ 2 * exp 1 :=
    mul_le_of_le_one_left (by positivity) (S.box.small S.i)
  have hu := Angular.tableSum_update_le S.net (S.unit hw) S.i
    (mul_nonneg (S.box.pos S.i).le (by positivity : 0 ≤ 2 * exp 1))
  rw [den, inv_mul_le_iff₀ (S.part_pos _ _ _), part, part, Angular.Z_zero, Angular.Z_zero,
    line, line, mul_zero, mul_comm _ (majorant _)]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (exp_monotone (mul_le_mul_of_nonneg_left hi (by positivity)))
    (Moderate.Coupling.tableSum_pos _).le)

theorem den_bound (hw : w ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) :
    1 ≤ S.den w r ∧ S.den w r ≤ majorant S.D ∧
      |S.grad 0 w r * S.den w r| ≤ majorant S.D := by
  have he := S.den_expansion hw
  obtain ⟨h0,h1,h2⟩ := he.bounded (S.den_sum hw) (he.at_zero.symm.trans (S.den_zero w)) hr
  exact ⟨h0,h1.trans (S.den_test hw),h2.trans (S.den_test hw)⟩

theorem den_abs (hw : w ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) :
    |S.den w r| ≤ majorant S.D ∧ |S.grad 0 w r * S.den w r| ≤ majorant S.D := by
  rw [abs_of_pos (S.den_pos _ _)]
  exact (S.den_bound hw hr).2

theorem den_approx (hw : w ∈ Icc 0 S.d) (K : ℕ) :
    Approx K (majorant S.D * exp (-K)) (S.den w) (fun r => S.grad 0 w r * S.den w r) :=
  ((S.den_expansion hw).approx (S.den_sum hw) K).mono le_rfl
    (mul_le_mul_of_nonneg_right (S.den_test hw) (exp_pos _).le)

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
