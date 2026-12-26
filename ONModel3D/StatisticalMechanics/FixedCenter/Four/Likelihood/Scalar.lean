module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Normal

/-! A terminal count squared is bounded by an exponential at a scale
whose effect on the ordinary angular action is at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

def speed (C : ℝ) := 1 / (4 * (1+C))

def cap (C : ℝ) := 16384 * (1+C)^2

theorem cap_nonneg (C : ℝ) : 0 ≤ cap C := by unfold cap; positivity

theorem fee_cap (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M) :
    fee M ≤ cap C * Real.exp (speed C*M) := by
  let a := speed C * M / 2
  have h : 8*(1+C)*a = M := by
    unfold a speed
    field_simp
    ring
  have hl : 1 + M ≤ 8*(1+C)*Real.exp a := by
    have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a)
      (by positivity : 0 ≤ 8*(1+C))
    linarith only [hu, h, hC]
  unfold fee
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (by norm_num : (0:ℝ) ≤ 256)).trans_eq ?_
  rw [mul_pow, sq (Real.exp a), ← Real.exp_add, show a+a = speed C*M by unfold a; ring, cap]
  ring

theorem exp_small {a : ℝ} (ha : 0 ≤ a) (hs : a ≤ 1/2) : Real.exp a - 1 ≤ 2*a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hp : Real.exp a ≤ 2 := by
    linarith only [h, mul_le_mul_of_nonneg_right hs (Real.exp_pos a).le]
  linarith only [h, mul_le_mul_of_nonneg_left hp ha]

theorem speed_le (hC : 0 ≤ C) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2*C) :
    x * Real.exp (speed C) - x ≤ 1 := by
  have hp : 0 ≤ speed C := by unfold speed; positivity
  have hs : speed C ≤ 1/2 := by
    rw [speed, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← mul_sub_one]
  refine (mul_le_mul_of_nonneg_left (exp_small hp hs) hx).trans ?_
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*speed C)).trans ?_
  unfold speed
  field_simp
  linarith

theorem fee_add_cap (hC : 0 ≤ C) (hK : 0 ≤ K) : fee K + cap C * 3 ≤ L C K := by
  have hk : (1+K)^2 ≤ (1+C+K)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc : (1+C)^2 ≤ (1+C+K)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold fee cap L
  linarith only [hk, hc, sq_nonneg (1+C+K)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
