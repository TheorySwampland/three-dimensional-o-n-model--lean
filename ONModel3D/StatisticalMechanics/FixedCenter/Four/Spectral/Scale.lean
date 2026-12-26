module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Signal
import Mathlib.Tactic

/-! Converting the information bound to the trace budget when the
block side is at most the inverse square root of the sampling rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

variable {p ε C D : ℝ} {R : ℕ}

theorem amp_sqrt_le (hp : 0 < p) (hR : 0 < R) (hr : p * (R:ℝ)^2 ≤ 1) :
    Real.sqrt (p + amp R ^ 2) * R ≤ 2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), add_mul]
  have h : amp R ^ 2 * (R:ℝ)^2 = (1/8:ℝ)^2 := by
    rw [← mul_pow, amp]
    field_simp
  rw [h]
  linarith only [hr]

def loss (ε : ℝ) := 1 + 2 / ε^2

theorem loss_pos (ε : ℝ) : 0 < loss ε := by unfold loss; positivity

theorem rate_le (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) : p ≤ p ^ (1-ε) := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hp'
    (show 1-ε ≤ 1 by linarith only [hε])

theorem log_le (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) :
    p * (1 + Real.log p ^ 2) ≤ loss ε * p ^ (1-ε) := by
  have hx := mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hp.le hp') (neg_nonpos.mpr hε.le)
  have h1 : ε^2 * Real.log p^2 ≤ 2 * Real.exp (Real.log p * -ε) := by
    nlinarith only [hx, Real.quadratic_le_exp_of_nonneg hx]
  have h2 : Real.log p^2 ≤ 2 / ε^2 * p ^ (-ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Real.rpow_def_of_pos hp]
    exact (mul_comm _ _).le.trans h1
  rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one, loss, mul_left_comm _ p]
  exact mul_le_mul_of_nonneg_left (by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hp' (by linarith)) h2) hp.le

def coefficient (C D ε : ℝ) := C * (2 * D * loss ε + 2) + 32

theorem level_le_coefficient (hC : 0 < C) (hD : 0 < D) (ε : ℝ) :
    C ≤ coefficient C D ε := by
  unfold coefficient
  nlinarith only [hC, mul_nonneg hC.le (mul_pos hD (loss_pos ε)).le]

theorem coefficient_pos (hC : 0 < C) (hD : 0 < D) (ε : ℝ) :
    0 < coefficient C D ε := hC.trans_le (level_le_coefficient hC hD ε)

theorem small_bound {n e : ℝ} (hn : 0 ≤ n) (hC : 0 < C) (hD : 0 < D)
    (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) (hR : 0 < R) (hr : p * (R:ℝ)^2 ≤ 1)
    (he : e ≤ D * n * p * (1 + Real.log p ^ 2) * Real.sqrt (p + amp R ^ 2)) :
    C * ((R:ℝ)^2 * e + n*p + n*p) ≤ coefficient C D ε * n * p ^ (1-ε) * R := by
  have h1 : (R:ℝ)^2 * e ≤ 2 * D * loss ε * n * p ^ (1-ε) * R := by
    have hs := mul_le_mul (log_le hp hp' hε) (amp_sqrt_le hp hR hr)
      (by positivity) (mul_nonneg (loss_pos ε).le (by positivity))
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ D * n * R)
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg (R:ℝ))).trans (by linarith only [hm])
  have h2 : n*p ≤ n * p ^ (1-ε) * R :=
    (mul_le_mul_of_nonneg_left (rate_le hp hp' hε) hn).trans
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hR))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h2) hC.le).trans ?_
  unfold coefficient
  linarith only [show 0 ≤ n * p ^ (1-ε) * R by positivity]

theorem large_bound {n : ℝ} (hn : 0 ≤ n) (hC : 0 < C) (hD : 0 < D)
    (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) (hR : 0 < R) (hl : 1/8 ≤ p) :
    4*n ≤ coefficient C D ε * n * p ^ (1-ε) * R := by
  have hc : 32 ≤ coefficient C D ε := by
    have := loss_pos ε
    unfold coefficient
    exact le_add_of_nonneg_left (by positivity)
  have h1 := mul_le_mul hc (hl.trans (rate_le hp hp' hε)) (by norm_num)
    (coefficient_pos hC hD ε).le
  have h2 := mul_le_mul_of_nonneg_right h1 hn
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg
    (mul_nonneg (coefficient_pos hC hD ε).le hn) (by positivity)) (Nat.one_le_cast.mpr hR))
  linarith only [h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
