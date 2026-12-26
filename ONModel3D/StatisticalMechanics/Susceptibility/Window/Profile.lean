module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Hat

/-! The two hats obey the same bounds. The inner hat is also useful as a
spatial cutoff, since its deficit from one is exactly the truncated distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

variable {p n : ℕ}

/-- Unit-size weights with time support at most 3n and slope at most 1/n. -/
structure Profile (n : ℕ) (w : ZMod p → ℝ) : Prop where
  size : ∀ x, |w x| ≤ 1
  off : ∀ x, 3 * n ≤ level x → w x = 0
  slope : ∀ x y, |w x - w y| ≤ (level (x-y) : ℝ) / n

theorem ramp_slope (n : ℕ) (b : ℝ) (x y : ZMod p) :
    |max (b - (level x : ℝ) / n) 0 - max (b - (level y : ℝ) / n) 0| ≤
      (level (x-y) : ℝ) / n := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_level_sub_le x y) (by positivity)

theorem a_profile (p : ℕ) (hn : 0 < n) : Profile n (a n : ZMod p → ℝ) where
  size x := by rw [abs_of_nonneg (a_nonneg _ _)]; exact a_le_one n x
  off _ h := a_eq_zero hn (by omega)
  slope := ramp_slope n 1

theorem c_profile (p : ℕ) (hn : 0 < n) : Profile n (c n : ZMod p → ℝ) where
  size x := by rw [abs_of_nonneg (c_nonneg _ _)]; exact c_le_one n x
  off _ h := c_eq_zero hn h
  slope x y := by
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    exact max_le (ramp_slope n 3 x y) (by rw [sub_self, abs_zero]; positivity)

/-- Distance divided by the cutoff scale and capped at one. -/
def weight (n k : ℕ) : ℝ := min 1 ((k : ℝ) / n)

theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by unfold weight; positivity

theorem weight_le_one (n k : ℕ) : weight n k ≤ 1 := min_le_left _ _

theorem weight_mono (n : ℕ) : Monotone (weight n) := by
  intro i j hij
  exact min_le_min le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

theorem weight_eq {k : ℕ} (hn : 0 < n) (hk : k ≤ n) : weight n k = (k : ℝ) / n :=
  min_eq_right ((div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hk))

theorem a_deficit (n : ℕ) (x : ZMod p) : |1 - a n x| = weight n (level x) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (a_le_one n x)), a, weight]
  by_cases h : (level x : ℝ) / n ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), min_eq_left (le_of_not_ge h), sub_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
