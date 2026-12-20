module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.DyadicScale

/-! Uniform summability after the logarithmic threshold in os/time.md (6).
The extra number of insertions in the real telescoping bound is kept
until this last scalar estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Real

variable {s j : ℕ} {D q u : ℝ}

private theorem prefactor (hq : 65536 * log (exp 1 + s) ≤ q) :
    (s + 3 : ℝ) * q ≤ exp (q/32) := by
  have h := log_letters s
  have hq' : 65536 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have hs : (s : ℝ) ≤ exp (q/512) := by
    refine (le_add_of_nonneg_left (exp_pos 1).le).trans ?_
    exact (log_le_iff_le_exp (by positivity)).mp (by linarith)
  have hl : 4*q ≤ exp (q/64) := by
    have h2 := pow_div_factorial_le_exp (q/64) (by positivity) 2
    norm_num at h2
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') hp.le]
  calc
    _ ≤ 4*q * exp (q/512) := by
      rw [show 4*q * exp (q/512) = 4 * exp (q/512) * q by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [one_le_exp (by positivity : 0 ≤ q/512)]) hp.le
    _ ≤ exp (q/64) * exp (q/512) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ exp (q/32) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem tail_small (hq : 65536 * log (exp 1 + s) ≤ q)
    (hj : (j+1:ℝ) ≤ q) (hu : exp (q/32) ≤ u) :
    2 * (s : ℝ) * (sqrt (2*q))^s * exp (-u) ≤ (1/2:ℝ)^(j+1) := by
  have h := log_letters s
  have hp : 1 ≤ q := by linarith
  have hp' : 0 < q := by linarith
  have he : 2 ≤ exp q := by linarith [add_one_le_exp q]
  have hs : (s:ℝ) ≤ exp q := by
    refine (le_add_of_nonneg_left (exp_pos 1).le).trans ?_
    exact (log_le_iff_le_exp (by positivity)).mp (by linarith)
  have hr : sqrt (2*q) ≤ exp q := by
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ q+1) (add_one_le_exp q) 2]
  have hj' : (2:ℝ)^(j+1) ≤ exp q := by
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
      (j+1)).trans ?_
    rw [← exp_natCast_mul,Nat.cast_add,Nat.cast_one,mul_one]
    exact exp_le_exp.mpr hj
  rw [one_div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp q * exp q * (exp q)^s * exp (-u) * exp q := by gcongr
    _ = exp ((s+3:ℝ)*q-u) := by
      rw [← exp_natCast_mul,← exp_add,← exp_add,← exp_add,← exp_add]
      congr 1
      ring
    _ ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr ((prefactor hq).trans hu))

theorem tail_scale (hD : 65536 ≤ D) (hu : exp (scale D s j / 32) ≤ u) :
    2 * (s : ℝ) * (sqrt (2 * scale D s j))^s * exp (-u) ≤ (1/2:ℝ)^(j+1) := by
  have hD' : 1 ≤ D := by linarith
  exact tail_small ((mul_le_mul_of_nonneg_right hD (zero_le_one.trans (log_letters s))).trans
    (scale_base hD' s j)) (scale_index hD' s j) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
