module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Shape
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The lengths of a rough cut at large scales. The box is longer than every
multiple of `R ^ 3`, the band is thinner than `R` and thicker than every cube of
the multiscale analysis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter
open scoped Topology

variable {ε : ℝ}

/-- Comparison of two powers of a large scale. -/
theorem eventually_rpow_le {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ R : ℕ in atTop, c * (R:ℝ) ^ a ≤ (R:ℝ) ^ b := by
  have h1 := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h1.eventually_ge_atTop c, eventually_ge_atTop 1] with R hR h0
  have hp : (0:ℝ) < R := by exact_mod_cast h0
  have h2 : (R:ℝ) ^ b = (R:ℝ) ^ (b - a) * (R:ℝ) ^ a := by rw [← Real.rpow_add hp, sub_add_cancel]
  rw [h2]
  exact mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hp.le _)

theorem le_extent (R : ℕ) : (R:ℝ) ^ (3.003 : ℝ) ≤ extent R := Nat.le_ceil _

theorem eventually_extent_le : ∀ᶠ R : ℕ in atTop, (extent R : ℝ) ≤ (R:ℝ) ^ 4 := by
  filter_upwards [eventually_rpow_le (a := 3.003) (b := 4) (by norm_num) 2,
    eventually_ge_atTop 1] with R hR h1
  have hp : (1:ℝ) ≤ R := by exact_mod_cast h1
  have h2 := (Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hp) (3.003:ℝ))).le
  have h3 := Real.one_le_rpow hp (show (0:ℝ) ≤ 3.003 by norm_num)
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hR
  change (extent R : ℝ) ≤ _ at h2
  linarith only [h2, h3, hR]

/-- The box is much longer than `R ^ 3`. -/
theorem eventually_cube_le (c : ℝ) : ∀ᶠ R : ℕ in atTop, c * (R:ℝ) ^ 3 ≤ extent R := by
  filter_upwards [eventually_rpow_le (a := 3) (b := 3.003) (by norm_num) c] with R hR
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hR
  exact hR.trans (le_extent R)

/-- The box is much longer than `R`. -/
theorem eventually_mul_le_extent (c : ℝ) : ∀ᶠ R : ℕ in atTop, c * R ≤ extent R := by
  filter_upwards [eventually_cube_le |c|, eventually_ge_atTop 1] with R hR h1
  have hp : (1:ℝ) ≤ R := by exact_mod_cast h1
  refine le_trans ?_ hR
  refine mul_le_mul (le_abs_self c) ?_ (zero_le_one.trans hp) (abs_nonneg c)
  exact le_self_pow₀ hp (by norm_num)

theorem le_inset (ε : ℝ) (R : ℕ) : ε * R ≤ inset ε R := Nat.le_ceil _

theorem inset_lt (hε : 0 < ε) (R : ℕ) : (inset ε R : ℝ) < ε * R + 1 :=
  Nat.ceil_lt_add_one (by positivity)

theorem eventually_inset_le (hε : ε ∈ Set.Ioo (0:ℝ) (1/4)) :
    ∀ᶠ R : ℕ in atTop, inset ε R ≤ R := by
  filter_upwards [eventually_ge_atTop 2] with R hR
  have h1 := inset_lt hε.1 R
  have hp : (2:ℝ) ≤ R := by exact_mod_cast hR
  have h2 := mul_le_mul_of_nonneg_right hε.2.le (zero_le_two.trans hp)
  have h3 : (inset ε R : ℝ) ≤ R := by linarith only [h1, h2, hp]
  exact_mod_cast h3

theorem eventually_inset_box (hε : ε ∈ Set.Ioo (0:ℝ) (1/4)) :
    ∀ᶠ R : ℕ in atTop, 2 * inset ε R ≤ extent R := by
  filter_upwards [eventually_inset_le hε, eventually_mul_le_extent 2] with R h1 h2
  have h3 : ((2 * R : ℕ) : ℝ) ≤ extent R := by push_cast; exact h2
  have h4 : 2 * R ≤ extent R := by exact_mod_cast h3
  omega

/-- The cubes of the multiscale analysis are thin compared with the band. -/
theorem eventually_small (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop,
    ∀ j : ℕ, (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ) → 8 * (2 * 2 ^ j) + 4 < inset ε R := by
  filter_upwards [eventually_rpow_le (a := 1/8) (b := 1) (by norm_num) (21/ε),
    eventually_ge_atTop 1] with R hR h1 j hj
  have hp : (1:ℝ) ≤ R := by exact_mod_cast h1
  have h2 := Real.one_le_rpow hp (show (0:ℝ) ≤ 1/8 by norm_num)
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at hR
  have h3 := le_inset ε R
  have h4 : ((8 * (2 * 2 ^ j) + 4 : ℕ) : ℝ) < inset ε R := by
    push_cast
    linarith only [hR, h2, h3, hj]
  exact_mod_cast h4

/-- The number of dyadic scales below `R ^ (1/8)`. -/
theorem exists_top (R : ℕ) (hR : 1 ≤ R) : ∃ J : ℕ,
    (2:ℝ) ^ J ≤ (R:ℝ) ^ (1/8 : ℝ) ∧ (R:ℝ) ^ (1/8 : ℝ) < 2 ^ (J+1) := by
  have hp : (1:ℝ) ≤ R := by exact_mod_cast hR
  exact exists_nat_pow_near (Real.one_le_rpow hp (by norm_num)) one_lt_two

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
