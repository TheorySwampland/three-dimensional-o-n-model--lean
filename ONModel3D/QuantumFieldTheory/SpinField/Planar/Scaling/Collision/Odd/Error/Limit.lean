module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Error
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price

/-! Choose the total step length first to suppress the surviving
geometric term. At that fixed total the price and the exponential
growth bound are constants, so subdivision removes the other errors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter
open scoped Topology

variable {C h : ℝ}

theorem error_nonneg (hC : 0 ≤ C) (hh : 0 ≤ h) (k : ℕ) : 0 ≤ error C h k := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [error]
    exact add_nonneg (mul_nonneg (by positivity) ih) (mul_nonneg hC (sq_nonneg _))

private theorem error_pow (hC : 0 ≤ C) (hh : 0 ≤ h) (k : ℕ) :
    error C h k ≤ h * (1 + (k : ℝ) * h * C) * (1 + 2097152 * h)^k := by
  have hr : 1 ≤ 1 + 2097152 * h := le_add_of_nonneg_right (by positivity)
  induction k with
  | zero => simp [error]
  | succ k ih =>
    rw [error]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hr))
      (le_mul_of_one_le_right (mul_nonneg hC (sq_nonneg h)) (one_le_pow₀ (n := k+1) hr))).trans_eq ?_
    rw [Nat.cast_succ, pow_succ]
    ring

private theorem pow_le_exp {x : ℝ} (hx : 0 ≤ 1 + x) (k : ℕ) :
    (1 + x)^k ≤ Real.exp ((k : ℝ) * x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hx ((add_comm 1 x).le.trans (Real.add_one_le_exp x)) k

theorem error_le (hC : 0 ≤ C) (hh : 0 ≤ h) (k : ℕ) :
    error C h k ≤ h * (1 + (k : ℝ) * h * C) * Real.exp (2097152 * ((k : ℝ) * h)) := by
  refine (error_pow hC hh k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_left_comm]
  exact pow_le_exp (by positivity) k

private theorem final_le {R U : ℝ} (P : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hh : 0 ≤ h) (h1 : h ≤ 1) {k : ℕ} (hk : (k : ℝ) * h = U) :
    finalError C R P h k ≤
      (513 * (1 + U * C) * Real.exp (2097152 * U) + 3 * P) * h +
        512 * R * Real.exp (-U) := by
  have he := error_le hC hh k
  rw [hk] at he
  have hg : (1-h)^k ≤ Real.exp (-U) := by
    rw [sub_eq_add_neg, ← hk, ← mul_neg]
    exact pow_le_exp (by linarith only [h1]) k
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 513))
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 512 * R))) (le_refl (3 * P * h))).trans_eq ?_
  ring

theorem exists_steps (d : ℕ) {M R ε : ℝ} (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (T h : ℝ) (k : ℕ), 0 < T ∧ 0 < h ∧ h ≤ 1 ∧ M*h ≤ 1/8 ∧ (k : ℝ)*(M*h) ≤ T ∧
      finalError (remainder d T M + R) R (price d T) h k ≤ ε := by
  have ht : Tendsto (fun U : ℝ => 512 * R * Real.exp (-U)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (512 * R)
  obtain ⟨U,hU,hu⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const (half_pos hε))).exists
  let T := M * U
  let C := remainder d T M + R
  let Z := 513 * (1 + U * C) * Real.exp (2097152 * U) + 3 * price d T
  have hT : 0 < T := mul_pos hM hU
  have hP := zero_le_one.trans (price_one d hT.le)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hP (by positivity : 0 ≤ M^2 + 32)) hR.le
  have hh : Tendsto (fun k : ℕ => U / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd (a : ℝ) : Tendsto (fun k : ℕ => a * (U / (k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hh.const_mul a
  obtain ⟨k,hk,h1,hm,hz⟩ := ((eventually_gt_atTop 0).and
    ((hh.eventually_lt_const zero_lt_one).and
      (((hd M).eventually_lt_const (by norm_num : (0:ℝ) < 1/8)).and
        ((hd Z).eventually_lt_const (half_pos hε))))).exists
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs := div_pos hU hk'
  have he := mul_div_cancel₀ U hk'.ne'
  refine ⟨T, U / k, k, hT, hs, h1.le, hm.le, ?_, ?_⟩
  · rw [mul_left_comm, he]
  · exact (final_le (price d T) hC hR.le hs.le h1.le he).trans
      ((add_le_add hz.le hu.le).trans_eq (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
