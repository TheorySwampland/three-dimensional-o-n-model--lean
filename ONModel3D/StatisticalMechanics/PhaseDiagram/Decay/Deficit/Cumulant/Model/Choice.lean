module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Sum

/-! The choice of the numbers of the merging: for `n` large and at most `n` labels the layers have
the ratio `n ^ 20`, the averages the order `a d`, and their norm is a power of `n`. Section 一 of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Real

/-- The numbers of the merging for the parameter `n` and `d` labels. -/
def choice (ε c : ℝ) (a n d J : ℕ) (L β ρ : ℝ) : Param where
  d := d
  K := a * d
  M := n ^ 20
  J := J
  L := L
  β := β
  ρ := ρ
  ε := ε
  Λ := c * ((a * d : ℕ) : ℝ) ^ 6

/-- The conditions on `n`. -/
structure Large (ε c : ℝ) (a n : ℕ) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  high : 24 / ε ≤ a
  big : 8 ≤ c
  base : 700 ≤ (n:ℝ)
  source : 8 * Source.gain ≤ n
  norm : c * (a:ℝ) ^ 6 ≤ n
  order : 2 * (a:ℝ) ^ 2 ≤ n
  ratio : 36 / ε ≤ n

variable {ε c L β ρ : ℝ} {a n d J : ℕ}

theorem exists_large (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 8 ≤ c) :
    ∃ a n₀ : ℕ, ∀ n ≥ n₀, Large ε c a n := by
  obtain ⟨a, ha⟩ := exists_nat_ge (24 / ε)
  obtain ⟨n₀, h⟩ := exists_nat_ge (700 + 8 * Source.gain + c * (a:ℝ) ^ 6 + 2 * (a:ℝ) ^ 2 + 36 / ε)
  have hg : 0 < Source.gain := by norm_num [Source.gain]
  have h1 : 0 ≤ c * (a:ℝ) ^ 6 := by positivity
  have h2 : 0 ≤ 2 * (a:ℝ) ^ 2 := by positivity
  have h3 : 0 ≤ 36 / ε := by positivity
  refine ⟨a, n₀, fun n hn => ?_⟩
  have h4 : (n₀:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hε, hε1, ha, hc, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem Large.a_ge (h : Large ε c a n) : 24 ≤ a := by
  have h1 : (24:ℝ) ≤ 24 / ε := by
    rw [le_div_iff₀ h.ε_pos]; linarith [h.ε_le]
  exact_mod_cast h1.trans h.high

/-- The norm of the averages. -/
theorem Large.norm_le (h : Large ε c a n) (hd : d ≤ n) :
    c * ((a * d : ℕ) : ℝ) ^ 6 ≤ (n:ℝ) ^ 7 := by
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hc := h.big
  calc c * ((a * d : ℕ) : ℝ) ^ 6 = c * (a:ℝ) ^ 6 * d ^ 6 := by push_cast; ring
    _ ≤ (n:ℝ) * (n:ℝ) ^ 6 := by gcongr; exact h.norm
    _ = _ := by ring

theorem Large.norm_ge (h : Large ε c a n) (hd1 : 1 ≤ d) : 8 ≤ c * ((a * d : ℕ) : ℝ) ^ 6 := by
  have h1 : (1:ℝ) ≤ ((a * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := h.a_ge; omega) (by omega))
  have := one_le_pow₀ h1 (n := 6)
  nlinarith [h.big]

theorem Large.fits (h : Large ε c a n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hL : 0 < L) (hβ : 0 < β)
    (hρ : 0 ≤ ρ) : (choice ε c a n d J L β ρ).Fits := by
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hx := h.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  have ha := h.a_ge
  have hK : 1 ≤ a * d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hK' : (1:ℝ) ≤ ((a * d : ℕ) : ℝ) := by exact_mod_cast hK
  have h20 : (n:ℝ) ^ 3 ≤ n ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
  have hΛ := h.norm_ge hd1
  have hc := h.big
  have hg : 0 < Source.gain := by norm_num [Source.gain]
  refine ⟨hd1, hK, ?_, ?_, ?_, hL, hβ, hρ, h.ε_pos.le, by change 1 ≤ c * _; linarith, ?_, ?_⟩
  · change 3 ≤ n ^ 20
    have : (3:ℝ) ≤ (n:ℝ) ^ 20 := le_trans (by nlinarith [sq_nonneg (n:ℝ)]) h20
    exact_mod_cast this
  · change 2 * (a * d) ^ 2 ≤ n ^ 20
    have : 2 * ((a:ℝ) * d) ^ 2 ≤ (n:ℝ) ^ 20 := by
      refine le_trans ?_ h20
      calc 2 * ((a:ℝ) * d) ^ 2 = 2 * (a:ℝ) ^ 2 * d ^ 2 := by ring
        _ ≤ (n:ℝ) * (n:ℝ) ^ 2 := by gcongr; exact h.order
        _ = _ := by ring
    exact_mod_cast this
  · change 24 * d ≤ n ^ 20
    have : 24 * (d:ℝ) ≤ (n:ℝ) ^ 20 := le_trans (by nlinarith [sq_nonneg (n:ℝ)]) h20
    exact_mod_cast this
  · change 8 * ((a * d : ℕ) : ℝ) ^ 3 ≤ c * ((a * d : ℕ) : ℝ) ^ 6
    exact mul_le_mul hc (pow_le_pow_right₀ hK' (by norm_num)) (by positivity) (by linarith)
  · change (1 + c * ((a * d : ℕ) : ℝ) ^ 6) * (4 * Source.gain / ((n ^ 20 : ℕ) : ℝ) ^ 10) ^ (a * d) ≤ 1
    have h1 := h.norm_le hd
    have h2 : 4 * Source.gain / ((n ^ 20 : ℕ) : ℝ) ^ 10 ≤ 1 / n ^ 8 := by
      push_cast
      rw [← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc 4 * Source.gain * (n:ℝ) ^ 8 ≤ (n:ℝ) * (n:ℝ) ^ 8 := by gcongr; linarith [h.source]
        _ = (n:ℝ) ^ 9 := by ring
        _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
    have h3 : 1 / (n:ℝ) ^ 8 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hx1
    have h4 : 0 ≤ 4 * Source.gain / ((n ^ 20 : ℕ) : ℝ) ^ 10 := by positivity
    calc _ ≤ (2 * (n:ℝ) ^ 7) * (1 / n ^ 8) := by
          refine mul_le_mul ?_ ((pow_le_of_le_one h4 (h2.trans h3) (by omega)).trans h2)
            (by positivity) (by positivity)
          linarith [one_le_pow₀ hx1 (n := 7)]
      _ = 2 / n := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith

/-- The factor in front of the errors. -/
theorem Large.factor (h : Large ε c a n) (hd1 : 1 ≤ d) (hd : d ≤ n) :
    2 * d * (2 * ((1 + c * ((a * d : ℕ) : ℝ) ^ 6) * (4 * (2 * d : ℕ)) ^ (2 * d))) *
      ((n ^ 20 : ℕ) : ℝ) ^ (2 * d) ≤ (n:ℝ) ^ (53 * d) := by
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hx := h.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  have h1 := h.norm_le hd
  have h2 := one_le_pow₀ hx1 (n := 7)
  have h3 : (4 * ((2 * d : ℕ) : ℝ)) ≤ (n:ℝ) ^ 2 := by push_cast; nlinarith
  have hΛ := h.norm_ge hd1
  calc _ ≤ 2 * (n:ℝ) * (2 * ((2 * n ^ 7) * ((n:ℝ) ^ 2) ^ (2 * d))) * ((n:ℝ) ^ 20) ^ (2 * d) := by
        push_cast at h3 hΛ h1 ⊢
        gcongr
        linarith
    _ = 8 * (n:ℝ) ^ 8 * n ^ (44 * d) := by rw [← pow_mul, ← pow_mul]; ring
    _ ≤ (n:ℝ) ^ 9 * n ^ (44 * d) := by
        gcongr
        calc 8 * (n:ℝ) ^ 8 ≤ (n:ℝ) * (n:ℝ) ^ 8 := by gcongr; linarith
          _ = _ := by ring
    _ ≤ (n:ℝ) ^ (9 * d) * n ^ (44 * d) := by gcongr; omega
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem Large.first (h : Large ε c a n) (hd1 : 1 ≤ d) (hd : d ≤ n) :
    (n:ℝ) ^ (53 * d) * exp (1 - ((n ^ 20 : ℕ) : ℝ) / (12 * d)) ≤ 1/4 := by
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hd0 : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hx := h.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hx0 : (0:ℝ) < n := by linarith
  have h1 : (n:ℝ) ^ (53 * d) ≤ exp (53 * n ^ 2) := by
    calc (n:ℝ) ^ (53 * d) ≤ exp n ^ (53 * d) := by
          gcongr; linarith [add_one_le_exp (n:ℝ)]
      _ = exp ((53 * d : ℕ) * n) := (exp_natCast_mul _ _).symm
      _ ≤ _ := exp_le_exp.2 (by push_cast; nlinarith)
  have h2 : (n:ℝ) ^ 3 / 12 ≤ ((n ^ 20 : ℕ) : ℝ) / (12 * d) := by
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc (n:ℝ) ^ 3 * (12 * d) ≤ (n:ℝ) ^ 3 * (12 * (n:ℝ)) := by gcongr
      _ = (n:ℝ) ^ 4 * 12 := by ring
      _ ≤ (n:ℝ) ^ 20 * 12 := by gcongr; linarith
  have h3 : 53 * (n:ℝ) ^ 2 + 3 ≤ n ^ 3 / 12 := by nlinarith [sq_nonneg (n:ℝ), mul_pos hx0 hx0]
  calc _ ≤ exp (53 * n ^ 2) * exp (1 - ((n ^ 20 : ℕ) : ℝ) / (12 * d)) := by gcongr
    _ = exp (53 * n ^ 2 + (1 - ((n ^ 20 : ℕ) : ℝ) / (12 * d))) := (exp_add _ _).symm
    _ ≤ exp (-(2:ℝ)) := exp_le_exp.2 (by linarith)
    _ ≤ 1/4 := by
        rw [exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have := add_one_le_exp (1:ℝ)
        calc (4:ℝ) ≤ exp 1 * exp 1 := by nlinarith
          _ = exp 2 := by rw [← exp_add]; norm_num

theorem Large.second (h : Large ε c a n) (hd1 : 1 ≤ d) (hd : d ≤ n) :
    (n:ℝ) ^ (53 * d) * (√(1 + c * ((a * d : ℕ) : ℝ) ^ 6) *
      √(4 * Source.gain / ((n ^ 20 : ℕ) : ℝ) ^ 10) ^ (a * d) * ((n ^ 20 : ℕ) : ℝ) ^ (2 * d)) ≤
        1/4 := by
  have hx := h.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hx0 : (0:ℝ) < n := by linarith
  have ha := h.a_ge
  have h1 := h.norm_le hd
  have hΛ := h.norm_ge hd1
  have h2 := one_le_pow₀ hx1 (n := 7)
  have hg : 0 < Source.gain := by norm_num [Source.gain]
  have e1 : √(1 + c * ((a * d : ℕ) : ℝ) ^ 6) ≤ (n:ℝ) ^ 8 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ 2 * (n:ℝ) ^ 7 := by linarith
      _ ≤ (n:ℝ) * (n:ℝ) ^ 7 := by gcongr; linarith
      _ = (n:ℝ) ^ 8 := by ring
      _ ≤ ((n:ℝ) ^ 8) ^ 2 := le_self_pow₀ (one_le_pow₀ hx1) (by norm_num)
  have e2 : √(4 * Source.gain / ((n ^ 20 : ℕ) : ℝ) ^ 10) ≤ ((n:ℝ) ^ 99)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast
    rw [← pow_mul, inv_pow, ← pow_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    calc 4 * Source.gain * (n:ℝ) ^ (99 * 2) ≤ (n:ℝ) * (n:ℝ) ^ (99 * 2) := by gcongr; linarith [h.source]
      _ = (n:ℝ) ^ 199 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  have e3 : √(4 * Source.gain / ((n ^ 20 : ℕ) : ℝ) ^ 10) ^ (a * d) ≤ ((n:ℝ) ^ (99 * (24 * d)))⁻¹ := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) e2 _).trans ?_
    rw [inv_pow, ← pow_mul]
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 ?_)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
  calc _ ≤ (n:ℝ) ^ (53 * d) * ((n:ℝ) ^ 8 * ((n:ℝ) ^ (99 * (24 * d)))⁻¹ * ((n:ℝ) ^ 20) ^ (2 * d)) := by
        push_cast at e3 e1 ⊢
        gcongr
    _ = (n:ℝ) ^ (53 * d + 8 + 40 * d) * ((n:ℝ) ^ (99 * (24 * d)))⁻¹ := by
        rw [← pow_mul]; ring
    _ ≤ (n:ℝ) ^ (99 * (24 * d) - 1) * ((n:ℝ) ^ (99 * (24 * d)))⁻¹ := by
        gcongr; omega
    _ = (n:ℝ)⁻¹ := by
        have : 99 * (24 * d) = 99 * (24 * d) - 1 + 1 := by omega
        nth_rewrite 2 [this]
        rw [pow_succ]; field_simp
    _ ≤ 1/4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

theorem Large.small (h : Large ε c a n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hρ : ρ ≤ 2) :
    (choice ε c a n d J L β ρ).Small := by
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hd0 : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hx := h.base
  have hx1 : (1:ℝ) ≤ n := by linarith
  refine ⟨hρ, ?_, ?_, ?_⟩
  · change 12 * (d:ℝ) * (2 * d + 1) ≤ ((n ^ 20 : ℕ) : ℝ) * ε
    have h1 := (div_le_iff₀ h.ε_pos).1 h.ratio
    push_cast
    calc 12 * (d:ℝ) * (2 * d + 1) ≤ 36 * (n:ℝ) ^ 2 := by nlinarith
      _ ≤ (n:ℝ) * ε * (n:ℝ) ^ 2 := by gcongr
      _ = (n:ℝ) ^ 3 * ε := by ring
      _ ≤ (n:ℝ) ^ 20 * ε := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) h.ε_pos.le
  · change 4 * (d:ℝ) * ε + 2 * (2 * d + 1) ≤ ε * ((a * d : ℕ) : ℝ)
    have h1 := (div_le_iff₀ h.ε_pos).1 h.high
    push_cast
    nlinarith [h.ε_le, h.ε_pos, mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hd0)]
  · have h1 := h.factor hd1 hd
    have h2 := h.first hd1 hd
    have h3 := h.second hd1 hd
    refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
    rw [mul_add]
    refine (add_le_add h2 h3).trans (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
