module

public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Supremum

/-! Optimize the dyadic block size in neutrality/tile.md (5).
For x large, take the first dyadic radius above (1+4C) x log x.
The estimate works for all tilts of absolute value at least 1/x. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual

open Pressure

def factor (C : ℝ) : ℝ := 1 + 4 * C

def cutoff (C : ℝ) : ℝ := 64 + Real.exp 1 + 2 * factor C

def coefficient (C : ℝ) : ℝ := 1 / (8 * factor C) ^ 3

variable {g : ℝ → ℝ} {C x μ : ℝ}

theorem factor_ge (hC : 0 < C) : 1 ≤ factor C :=
  le_add_of_nonneg_right (by positivity)

theorem coefficient_pos (hC : 0 < C) : 0 < coefficient C := by
  have := zero_lt_one.trans_le (factor_ge hC)
  unfold coefficient
  positivity

theorem cutoff_ge (hC : 0 < C) : 64 ≤ cutoff C := by
  unfold cutoff
  linarith only [Real.exp_pos 1, factor_ge hC]

theorem cutoff_gt (hC : 0 < C) : 1 < cutoff C :=
  lt_of_lt_of_le (by norm_num) (cutoff_ge hC)

theorem log_ge (hC : 0 < C) (hx : cutoff C ≤ x) : 1 ≤ Real.log x := by
  have hx' := zero_lt_one.trans ((cutoff_gt hC).trans_le hx)
  rw [Real.le_log_iff_exp_le hx']
  unfold cutoff at hx
  linarith only [hx, factor_ge hC]

theorem block (hC : 0 < C) (hx : cutoff C ≤ x) :
    ∃ k : ℕ, factor C * x * Real.log x ≤ (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k ≤ 2 * factor C * x * Real.log x ∧ Real.log ((2 : ℝ) ^ k) ≤ 3 * Real.log x := by
  have hF := factor_ge hC
  have hx₁ := ((cutoff_gt hC).trans_le hx).le
  have hl := log_ge hC hx
  have hv := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF hx₁) hl
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hv (show (1 : ℝ) < 2 by norm_num)
  have hu : (2 : ℝ) ^ (k + 1) ≤ 2 * factor C * x * Real.log x := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hk zero_le_two).trans_eq (by ring)
  refine ⟨k + 1, hk'.le, hu, (Real.log_le_log (by positivity) hu).trans ?_⟩
  have hf := zero_lt_one.trans_le hF
  have hx' := zero_lt_one.trans_le hx₁
  have hl' := zero_lt_one.trans_le hl
  have hm : 2 * factor C ≤ x := by unfold cutoff at hx; linarith [Real.exp_pos 1]
  rw [Real.log_mul (by positivity) hl'.ne', Real.log_mul (by positivity) hx'.ne']
  linarith only [Real.log_le_log (by positivity) hm, Real.log_le_sub_one_of_pos hl']

theorem lower (hC : 0 < C) (ht : Tile g C) (hx : cutoff C ≤ x) (hμ : x⁻¹ ≤ |μ|) :
    coefficient C * (x⁻¹) ^ 3 / (Real.log x) ^ 2 ≤ g μ := by
  obtain ⟨k, hk, hu, hl⟩ := block hC hx
  have hF := zero_lt_one.trans_le (factor_ge hC)
  have hx' := zero_lt_one.trans ((cutoff_gt hC).trans_le hx)
  have hl₁ := log_ge hC hx
  have hl' := zero_lt_one.trans_le hl₁
  have hmain : factor C * Real.log x ≤ |μ| * (2 : ℝ) ^ k := by
    refine le_trans ?_ (mul_le_mul hμ hk (by positivity) (abs_nonneg _))
    exact le_of_eq (by field_simp)
  have hb : Real.log x ≤ (4 * (2 : ℝ) ^ k) ^ 3 * g μ := by
    refine le_trans ?_ (ht μ k)
    unfold factor at hmain
    linarith only [hmain, mul_le_mul_of_nonneg_left hl hC.le,
      mul_le_mul_of_nonneg_left hl₁ hC.le]
  calc
    _ = Real.log x / (4 * (2 * factor C * x * Real.log x)) ^ 3 := by
      unfold coefficient
      field_simp
      ring
    _ ≤ Real.log x / (4 * (2 : ℝ) ^ k) ^ 3 :=
      div_le_div_of_nonneg_left hl'.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu (by norm_num)) _)
    _ ≤ _ := (div_le_iff₀' (by positivity)).mpr hb

theorem gain (hC : 0 < C) (ht : Tile g C) (hμ : |μ| ∈ Set.Ioo (0 : ℝ) (cutoff C)⁻¹) :
    coefficient C * |μ| ^ 3 / Real.log (1 / |μ|) ^ 2 ≤ g μ := by
  have hx : cutoff C ≤ |μ|⁻¹ :=
    (inv_le_inv₀ (inv_pos.mpr hμ.1) (zero_lt_one.trans (cutoff_gt hC))).mp
      (by rw [inv_inv]; exact hμ.2.le)
  simpa only [inv_inv, one_div] using lower hC ht hx (μ := μ) (by rw [inv_inv])

theorem gain_pos (hC : 0 < C) (ht : Tile g C) (hμ : 0 < μ) : 0 < g μ := by
  let x := max (cutoff C) μ⁻¹
  have hx : cutoff C ≤ x := le_max_left _ _
  have hx' := zero_lt_one.trans ((cutoff_gt hC).trans_le hx)
  have hl' := zero_lt_one.trans_le (log_ge hC hx)
  have ht' : x⁻¹ ≤ |μ| := by
    rw [abs_of_pos hμ]
    exact ((inv_le_inv₀ hx' (inv_pos.mpr hμ)).mpr (le_max_right _ _)).trans_eq (inv_inv μ)
  have := coefficient_pos hC
  exact lt_of_lt_of_le (by positivity) (lower hC ht hx ht')

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual
end
