module

public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Nat.Choose.Basic

/-! Taylor multipliers for the single-site approximation in
continuity/cone-source.md, lines 48–67 and 105–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Asymptotics Filter
open scoped Topology

def damping (m k : ℕ) : ℝ := (m.descFactorial k : ℝ) / (m : ℝ)^k

theorem damping_nonneg (m k : ℕ) : 0 ≤ damping m k :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem damping_le_one (m k : ℕ) : damping m k ≤ 1 := by
  apply div_le_one_of_le₀ _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast Nat.descFactorial_le_pow m k

theorem damping_zero_of_lt {m k : ℕ} (hk : m < k) : damping m k = 0 := by
  rw [damping, Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_div]

theorem tendsto_damping (k : ℕ) : Tendsto (fun m => damping m k) atTop (𝓝 1) := by
  have hn : ∀ᶠ m : ℕ in atTop, (m : ℝ)^k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  exact (isEquivalent_iff_tendsto_one hn).mp (isEquivalent_descFactorial k)

theorem damping_div_factorial (m k : ℕ) :
    damping m k / (k.factorial : ℝ) = (m.choose k : ℝ) / (m : ℝ)^k := by
  rw [damping, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_right_comm,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

def multiplier (m n : ℕ) : ℝ := damping m (n/2)

theorem multiplier_nonneg (m n : ℕ) : 0 ≤ multiplier m n := damping_nonneg m (n/2)

theorem multiplier_le_one (m n : ℕ) : multiplier m n ≤ 1 := damping_le_one m (n/2)

theorem multiplier_zero_of_lt {m n : ℕ} (hn : 2*m+1 < n) : multiplier m n = 0 :=
  damping_zero_of_lt (by omega)

theorem tendsto_multiplier (n : ℕ) : Tendsto (fun m => multiplier m n) atTop (𝓝 1) :=
  tendsto_damping (n/2)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
