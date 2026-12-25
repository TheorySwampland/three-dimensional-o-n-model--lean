module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Exponent

/-! The parameters of the screening at the order `k`: the inequalities between powers of `k`
which hold for all large `k`. See the choice of constants in non-gaussianity/positive/prune.md
(1) and (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open Filter

/-- The level of the exponential moments. -/
def level (k : ℕ) : ℝ := (k:ℝ) ^ (1/1000 : ℝ)

/-- The inequalities for the order `k` with the constants of the estimates. -/
structure Choice (A Ce Cs Cc : ℝ) (k : ℕ) : Prop where
  one : (1:ℝ) ≤ k
  card : A * Real.log k * (A * (k:ℝ) ^ (6 * A)) ≤ (k:ℝ) ^ (7 * A)
  exp : (k:ℝ) ^ (7 * A) ≤ Real.exp (level k)
  size : (k:ℝ) ^ (7 * A) * (12 * Cs ^ 2 * (2 * level k) ^ 2) ≤ (k:ℝ) ^ (8 * A)
  scale : Ce * (Cs ^ 2 * A ^ 2 * (k:ℝ) ^ (1/1000 : ℝ)) * level k ^ (5/2 : ℝ) * √(8 * k) ≤
    (k:ℝ) ^ (0.51 : ℝ)
  layers : (A * Real.log k) ^ 2 * (k:ℝ) ^ (0.51 : ℝ) ≤ ((k:ℝ) ^ (0.26 : ℝ)) ^ 2
  final : 90 * ((k:ℝ) ^ (0.26 : ℝ)) ^ 2 ≤ (k:ℝ) ^ (0.53 : ℝ)
  many : (k:ℝ) ^ (7 * A) + A * Real.log k ≤ 2 * (k:ℝ) ^ (7 * A)
  clock : Ce * √(Cc * 48 * Cs ^ 2) * level k ^ 2 ≤ k
  lost : (2 + 300 * ((k:ℝ) ^ (8 * A)) ^ 2) * (10 * Ce * (k:ℝ) ^ (7 * A) * Real.exp (-level k)) ≤
    Real.exp (-(k:ℝ) ^ (1/2000 : ℝ))

theorem late_choice {A : ℝ} (hA : 1 ≤ A) (Ce Cs Cc : ℝ) (hCe : 0 ≤ Ce) :
    ∀ᶠ k : ℕ in atTop, Choice A Ce Cs Cc k := by
  have hA0 : 0 < A := by linarith
  have p1 := late_log (A ^ 2) hA0
  have p2 := late_exponential 1 (7 * A) (s := 1/2000) (t := 1/1000) (by norm_num) (by norm_num)
  have p3 := late_power (48 * Cs ^ 2) (a := 1/500) (b := A) (by linarith)
  have p4 := late_power (Ce * (Cs ^ 2 * A ^ 2) * √8) (a := 1/1000 + 1/400 + 1/2) (b := 0.51)
    (by norm_num)
  have p5 := late_log A (a := 1/200) (by norm_num)
  have p6 := late_power 90 (a := 0.52) (b := 0.53) (by norm_num)
  have p7 := late_log A (a := 7 * A) (by linarith)
  have p8 := late_power (Ce * √(Cc * 48 * Cs ^ 2)) (a := 1/500) (b := 1) (by norm_num)
  have p9 := late_exponential (3020 * Ce) (23 * A) (s := 1/2000) (t := 1/1000) (by norm_num)
    (by norm_num)
  filter_upwards [p1, p2, p3, p4, p5, p6, p7, p8, p9, eventually_ge_atTop 1] with
    k h1 h2 h3 h4 h5 h6 h7 h8 h9 hk1
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0:ℝ) < k := by linarith
  have pow2 (a : ℝ) : ((k:ℝ) ^ a) ^ 2 = (k:ℝ) ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, mul_comm]
    norm_num
  have hl2 : level k ^ 2 = (k:ℝ) ^ (1/500 : ℝ) := by
    rw [level, pow2]
    norm_num
  have hlog := Real.log_nonneg hk
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (k:ℝ) ^ (7 * A) = (k:ℝ) ^ A * (k:ℝ) ^ (6 * A) := by
      rw [← Real.rpow_add hk0]
      congr 1
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hk0.le (6 * A))
    linarith
  · have h10 : Real.exp (-(k:ℝ) ^ (1/2000 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hk0.le _))
    have h11 := h2.trans h10
    rw [one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h11
    exact h11
  · have e : (k:ℝ) ^ (8 * A) = (k:ℝ) ^ (7 * A) * (k:ℝ) ^ A := by
      rw [← Real.rpow_add hk0]
      congr 1
      ring
    rw [e, mul_pow, hl2]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h3) (Real.rpow_nonneg hk0.le _)
    ring
  · refine le_trans (le_of_eq ?_) h4
    have e1 : level k ^ (5/2 : ℝ) = (k:ℝ) ^ (1/400 : ℝ) := by
      rw [level, ← Real.rpow_mul hk0.le]
      norm_num
    rw [e1, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (k:ℝ), Real.rpow_add hk0,
      Real.rpow_add hk0]
    ring
  · have h10 : (A * Real.log k) ^ 2 ≤ (k:ℝ) ^ (1/100 : ℝ) := by
      refine (pow_le_pow_left₀ (by positivity) h5 2).trans_eq ?_
      rw [pow2]
      norm_num
    refine (mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg hk0.le _)).trans_eq ?_
    rw [← Real.rpow_add hk0, pow2]
    norm_num
  · rw [pow2]
    refine le_trans (le_of_eq ?_) h6
    norm_num
  · linarith
  · rw [hl2]
    simpa using h8
  · rw [pow2]
    refine le_trans ?_ h9
    have e : (k:ℝ) ^ (23 * A) = (k:ℝ) ^ (2 * (8 * A)) * (k:ℝ) ^ (7 * A) := by
      rw [← Real.rpow_add hk0]
      congr 1
      ring
    have h10 : (1:ℝ) ≤ (k:ℝ) ^ (2 * (8 * A)) := Real.one_le_rpow hk (by linarith)
    have h11 : 0 ≤ 10 * Ce * (k:ℝ) ^ (7 * A) * Real.exp (-level k) := by
      have := Real.rpow_nonneg hk0.le (7 * A)
      positivity
    have h12 : 2 + 300 * (k:ℝ) ^ (2 * (8 * A)) ≤ 302 * (k:ℝ) ^ (2 * (8 * A)) := by linarith
    refine (mul_le_mul_of_nonneg_right h12 h11).trans_eq ?_
    rw [e, level]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
