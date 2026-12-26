module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Rate

/-! Absorption of the marked initial gain, the improved heat and the diagonal error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Filter


variable {κ c : ℝ} {n : ℕ}

def initialCost (κ c : ℝ) (n : ℕ) :=
  startGain (firstOrder κ n) (thickness n) c (pairRadius κ n)

theorem initial_nonneg (κ c : ℝ) (hn : 1 ≤ n) : 0 ≤ initialCost κ c n := by
  have := thickness_pos hn
  have := pair_pos κ hn
  unfold initialCost startGain
  positivity

theorem initial_le (hκ : 0 < κ) (hc : κ ≤ c) (hn : 1 ≤ n) :
    initialCost κ c n ≤ (16*4^c + 4*4^(1/16:ℝ)) * radius κ n ^ 2 := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ) := zero_lt_one.trans_le h₁
  have h₃ : thickness n ^ c / pairRadius κ n ≤ 4 * radius κ n ^ 2 := by
    rw [thickness,pairRadius,radius,← Real.rpow_mul h₂.le,div_div_eq_mul_div,
      mul_div_right_comm,← Real.rpow_sub h₂,mul_comm,← Real.rpow_mul_natCast h₂.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁
      (by push_cast; linarith)) (by norm_num)
  have h₄ : (1/2:ℝ)^firstOrder κ n ≤ radius κ n ^ 2 := by
    have h₅ : (n:ℝ)^κ ≤ 2^firstOrder κ n := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (Nat.lt_two_pow_self (n := firstOrder κ n)).le
    rw [one_div,inv_pow]
    refine (inv_anti₀ (by positivity) h₅).trans ?_
    rw [← Real.rpow_neg h₂.le,radius,← Real.rpow_mul_natCast h₂.le]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by push_cast; linarith)
  unfold initialCost startGain
  linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (4:ℝ)^c by positivity),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (4:ℝ)^(1/16:ℝ) by positivity)]

theorem start_small (hκ : 0 < κ) (hc : κ ≤ c) :
    ∀ᶠ n : ℕ in atTop, initialCost κ c n ≤ radius κ n := by
  have h : Tendsto (radius κ) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < κ/1000)).comp tendsto_natCast_atTop_atTop
  have h₁ := h.const_mul (16*4^c + 4*4^(1/16:ℝ))
  rw [mul_zero] at h₁
  filter_upwards [eventually_ge_atTop 1,h₁.eventually_le_const zero_lt_one] with n hn h₂
  refine (initial_le hκ hc hn).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left (radius_pos _ hn).le h₂

theorem price_small (hκ : 0 < κ) (hc : κ ≤ c) {A X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) :
    ∀ᶠ n : ℕ in atTop, X * radius κ n ≤ shrink κ n ∧
      √A * (initialCost κ c n + √(Z*(X*radius κ n+radius κ n))) ≤ shrink κ n := by
  let Y := √A * (1+√(Z*(X+1)))
  have h₁ := (shrink_small hκ).const_mul X
  have h₂ := (shrink_small hκ).const_mul Y
  rw [mul_zero] at h₁ h₂
  filter_upwards [eventually_ge_atTop 1,start_small hκ hc,h₁.eventually_le_const zero_lt_one,
    h₂.eventually_le_const zero_lt_one] with n hn h₃ hx hy
  have h₄ : radius κ n ≤ shrink κ n^4 := by
    rw [← shrink_ten]
    exact pow_le_pow_of_le_one (shrink_pos _ hn).le (shrink_le hκ hn) (by decide)
  have h₅ : radius κ n ≤ shrink κ n^2 := h₄.trans
    (pow_le_pow_of_le_one (shrink_pos _ hn).le (shrink_le hκ hn) (by decide))
  have h₆ : √(Z*(X*radius κ n+radius κ n)) ≤ √(Z*(X+1)) * shrink κ n ^ 2 := by
    rw [show Z*(X*radius κ n+radius κ n) = Z*(X+1)*radius κ n by ring,
      Real.sqrt_mul (by positivity)]
    have h₇ := Real.sqrt_le_sqrt h₄
    rw [show shrink κ n ^ 4 = (shrink κ n ^ 2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at h₇
    exact mul_le_mul_of_nonneg_left h₇ (Real.sqrt_nonneg _)
  constructor
  · refine (mul_le_mul_of_nonneg_left h₅ hX.le).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_of_le_one_left (shrink_pos _ hn).le hx
  · refine (mul_le_mul_of_nonneg_left (add_le_add (h₃.trans h₅) h₆) (Real.sqrt_nonneg _)).trans ?_
    exact (le_of_eq (by unfold Y; ring)).trans (mul_le_of_le_one_left (shrink_pos _ hn).le hy)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
