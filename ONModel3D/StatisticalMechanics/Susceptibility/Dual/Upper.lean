module

public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Lower

/-! Dualize a single block of neutrality/tile.md (5). At dyadic radius
L the linear term controls every density of absolute value at most
1/(64 L²). The remaining cost is logarithmic in L divided by the volume. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual

open Pressure

variable {g : ℝ → ℝ} {C x v : ℝ}

theorem block_cost (ht : Tile g C) (k : ℕ) (hv : 64 * ((2 : ℝ) ^ k) ^ 2 * |v| ≤ 1) :
    dual g v ≤ C * (1 + Real.log ((2 : ℝ) ^ k)) / (4 * (2 : ℝ) ^ k) ^ 3 := by
  refine dual_le fun μ => ?_
  rw [le_div_iff₀' (by positivity)]
  have hm : (4 * (2 : ℝ) ^ k) ^ 3 * (μ * v) ≤ |μ| * (2 : ℝ) ^ k := by
    refine (mul_le_mul_of_nonneg_left (product_le μ v) (by positivity)).trans ?_
    calc
      _ = |μ| * (2 : ℝ) ^ k * (64 * ((2 : ℝ) ^ k) ^ 2 * |v|) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hv
  linarith only [hm, ht μ k]

theorem density_scale (hx : 64 ≤ x) :
    ∃ k : ℕ, 64 * ((2 : ℝ) ^ k) ^ 2 ≤ x ∧ (2 : ℝ) ^ k ≤ x ∧
      x ^ (3 / 2 : ℝ) ≤ 64 * (4 * (2 : ℝ) ^ k) ^ 3 := by
  have hx' : 0 < x := by linarith
  have h₈ : 8 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (by linarith : 1 ≤ Real.sqrt x / 8)
    (show (1 : ℝ) < 2 by norm_num)
  rw [pow_succ] at hk'
  have hs : 64 * ((2 : ℝ) ^ k) ^ 2 ≤ x := by
    have hsq := pow_le_pow_left₀ (by positivity) (by linarith : 8 * (2 : ℝ) ^ k ≤ Real.sqrt x) 2
    rw [Real.sq_sqrt hx'.le] at hsq
    linarith
  refine ⟨k, hs, ?_, ?_⟩
  · nlinarith [one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 2 by norm_num)]
  have he : x ^ (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx'.le]
    norm_num
  rw [he]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt x ≤ 16 * (2 : ℝ) ^ k)
    3).trans_eq (by ring)

theorem upper (hC : 0 < C) (ht : Tile g C) (hx : cutoff C ≤ x) (hv : |v| ≤ x⁻¹) :
    dual g v ≤ 128 * C * Real.log x / x ^ (3 / 2 : ℝ) := by
  obtain ⟨k, hs, hk, hpow⟩ := density_scale ((cutoff_ge hC).trans hx)
  have hx' := zero_lt_one.trans ((cutoff_gt hC).trans_le hx)
  have h₁ := log_ge hC hx
  have hl : 0 ≤ Real.log x := zero_le_one.trans h₁
  have hv' := (mul_le_mul hs hv (abs_nonneg v) hx'.le).trans_eq (mul_inv_cancel₀ hx'.ne')
  have hc : 1 + Real.log ((2 : ℝ) ^ k) ≤ 2 * Real.log x := by
    linarith only [h₁, Real.log_le_log (by positivity) hk]
  refine (block_cost ht k hv').trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hc hC.le) hpow (by positivity)
    (by positivity)).trans_eq (by ring)

theorem energy (hC : 0 < C) (ht : Tile g C) (hv : |v| ∈ Set.Ioo (0 : ℝ) (cutoff C)⁻¹) :
    dual g v ≤ 128 * C * |v| ^ (3 / 2 : ℝ) * Real.log (1 / |v|) := by
  have hx : cutoff C ≤ |v|⁻¹ :=
    (inv_le_inv₀ (inv_pos.mpr hv.1) (zero_lt_one.trans (cutoff_gt hC))).mp
      (by rw [inv_inv]; exact hv.2.le)
  refine (upper hC ht hx (v := v) (by rw [inv_inv])).trans_eq ?_
  rw [Real.inv_rpow hv.1.le, div_inv_eq_mul, one_div]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual
