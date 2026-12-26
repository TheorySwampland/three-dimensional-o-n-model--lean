module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Exponent

/-! Absorbing fixed constants and summing the centred terms of a history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter Finset

variable {r : ℕ} {x y a b : ℝ}

theorem cast_one (hr : 1 ≤ r) : (1:ℝ) ≤ r := by exact_mod_cast hr

theorem exp_mono (hr : 1 ≤ r) (h : a ≤ b) : (r:ℝ)^a ≤ (r:ℝ)^b :=
  Real.rpow_le_rpow_of_exponent_le (cast_one hr) h

theorem exp_mul (hr : 1 ≤ r) (h : x ≤ (r:ℝ)^a) (h' : y ≤ (r:ℝ)^b) (hy : 0 ≤ y)
    {z : ℝ} (hz : a+b ≤ z) : x*y ≤ (r:ℝ)^z := by
  refine (mul_le_mul h h' hy (by positivity)).trans ?_
  rw [← Real.rpow_add (Nat.cast_pos.mpr hr)]
  exact exp_mono hr hz

theorem exp_pow (hr : 1 ≤ r) (hx : 0 ≤ x) (h : x ≤ (r:ℝ)^a) (n : ℕ)
    {z : ℝ} (hz : a*n ≤ z) : x^n ≤ (r:ℝ)^z := by
  refine (pow_le_pow_left₀ hx h n).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg r)]
  exact exp_mono hr hz

theorem exp_const (x : ℝ) (ha : 0 < a) : ∀ᶠ r : ℕ in atTop, x ≤ (r:ℝ)^a := by
  simpa only [Real.rpow_zero, mul_one] using Screen.late_power x ha

theorem exp_allow (hx : 0 ≤ x) (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop, x^r ≤ (r:ℝ)^(a*r) := by
  filter_upwards [exp_const x ha, eventually_ge_atTop 1] with r h hr
  exact exp_pow hr hx h _ le_rfl

theorem exp_log (x : ℝ) (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop, x * Real.log r ≤ (r:ℝ)^a := Screen.late_log x ha

theorem exp_tail (x B : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop, x^r * (r:ℝ)^(-a*r) ≤ (r:ℝ)^(-B) := by
  have hh : ∀ᶠ r : ℕ in atTop, B/(a/2) ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [exp_allow hx (half_pos ha), hh, eventually_ge_atTop 1] with r h h' hr
  exact exp_mul hr h (le_refl _) (by positivity) (by
    linarith [(div_le_iff₀ (half_pos ha)).mp h'])

theorem range_le (r : ℕ) : (2*r + 1 : ℕ) ≤ 3^r := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [pow_succ]; omega

/-- The exponent in the square-root bound before transferring to a posterior. -/
def score (r a f : ℕ) (u δ : ℝ) : ℝ := 0.28 * a + 0.265 * f + δ * r + u

theorem score_trade (hr : 1 ≤ r) {c a f : ℕ} (ha : a ≤ c) {u : ℝ} :
    ((2*r : ℕ):ℝ)^(0.265 * ((c:ℝ) - a)) *
      (r:ℝ)^score r a f u 0.0006 ≤ 2^c * (r:ℝ)^score r c f u 0.0006 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg r), mul_assoc,
    ← Real.rpow_add (Nat.cast_pos.mpr hr)]
  have h : (a:ℝ) ≤ c := by exact_mod_cast ha
  refine mul_le_mul ?_ (exp_mono hr ?_) (by positivity) (by positivity)
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) a])
  · unfold score
    linarith

theorem score_sum :
    ∀ᶠ r : ℕ in atTop, ∀ (c f : ℕ), c ≤ 2*r → ∀ (u : ℝ),
      ∑ a ∈ range (c + 1), (c.choose a : ℝ) *
        ((2*r : ℕ):ℝ)^(0.265 * ((c:ℝ) - a)) * (r:ℝ)^score r a f u 0.0006 ≤
        (r:ℝ)^(0.29 * ((c:ℝ)+f) + 0.001 * r + u) := by
  filter_upwards [eventually_ge_atTop 1, exp_allow (show (0:ℝ) ≤ 16 by norm_num)
    (show (0:ℝ) < 0.0004 by norm_num)] with r hr h c f hc u
  have h₁ : ∑ a ∈ range (c + 1), (c.choose a : ℝ) = 2^c := by exact_mod_cast Nat.sum_range_choose c
  have h₂ : (2:ℝ)^c * 2^c ≤ 16^r := by
    rw [← pow_add, show (16:ℝ) = 2^4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (sum_le_sum (fun a ha => (mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (score_trade (f := f) (u := u) hr
      (Nat.lt_succ_iff.mp (mem_range.mp ha))) (Nat.cast_nonneg _)))).trans ?_
  rw [← sum_mul, h₁, ← mul_assoc]
  refine exp_mul hr (h₂.trans h) (le_refl _) (by positivity) ?_
  unfold score
  linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) f]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
