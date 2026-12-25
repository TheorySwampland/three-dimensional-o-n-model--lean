module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Weight
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Slow variation of two-sided geometric weights as the ratio tends to one,
arrival/radial.md, sections 二点的带权和 and 四阶的带权和. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Filter
open scoped Topology

variable {ρ C B : ℝ} {f : ℕ → ℝ}

theorem tendsto_ratio {u H : ℕ → ℝ} (hH : ∀ n, 0 < H n) (hu : ∀ n, 0 ≤ u n) (K : ℝ)
    (hK : ∀ n : ℕ, n * u n ≤ K * H n) : Tendsto (fun n => u n / H n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hu n) (hH n).le) ?_
    (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ (hH n) hn', mul_comm]
  exact hK n

/-- A geometric weight changes by a small proportion in one step. -/
theorem abs_near_step (h0 : 0 < ρ) (h1 : ρ < 1) (i j : ℕ) :
    |ρ ^ Nat.dist (i+1) j - ρ ^ Nat.dist i j| ≤ (ρ⁻¹ - 1) * ρ ^ Nat.dist i j := by
  have hp := pow_pos h0 (Nat.dist i j)
  have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ h0).mpr h1.le
  have hr : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ h0.ne'
  obtain h | h := lt_or_ge i j
  · have he : Nat.dist i j = Nat.dist (i+1) j + 1 := by simp only [Nat.dist]; omega
    have hq : ρ ^ Nat.dist (i+1) j = ρ⁻¹ * ρ ^ Nat.dist i j := by
      rw [he, pow_succ']
      field_simp
    rw [hq, ← sub_one_mul, abs_of_nonneg (mul_nonneg (by linarith) hp.le)]
  · have he : Nat.dist (i+1) j = Nat.dist i j + 1 := by simp only [Nat.dist]; omega
    rw [he, pow_succ', ← sub_one_mul, abs_mul, abs_of_pos hp, abs_of_neg (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    nlinarith

theorem rate_le {n : ℕ} (h0 : 1/2 ≤ ρ) (h1 : ρ < 1) (hl : 1 - 1/((n:ℝ)+3) < ρ) :
    (n:ℝ) * (ρ⁻¹ - 1) ≤ 2 := by
  have hρ : 0 < ρ := by linarith
  have h4 : 1 - ρ ≤ 1/((n:ℝ)+3) := by linarith
  have h5 : (n:ℝ) * (1 - ρ) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith
  have h6 : ρ⁻¹ - 1 = (1 - ρ) * ρ⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ hρ.ne']
  have h7 : ρ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hρ two_pos]
    linarith
  rw [h6, ← mul_assoc]
  nlinarith [inv_pos.mpr hρ]

theorem half_le {n : ℕ} (hl : 1 - 1/((n:ℝ)+3) < ρ) : 1/2 ≤ ρ := by
  have : 1/((n:ℝ)+3) ≤ 1/3 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

theorem near_le_two_pow (h0 : 1/2 ≤ ρ) (h1 : ρ < 1) (i j : ℕ) :
    ρ ^ Nat.dist i j ≤ 2^i * ρ^j := by
  have hρ : 0 < ρ := by linarith
  have h2 : 1 ≤ 2^i * ρ^i := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  calc ρ ^ Nat.dist i j ≤ (2^i * ρ^i) * ρ ^ Nat.dist i j :=
        le_mul_of_one_le_left (by positivity) h2
    _ = 2^i * ρ^(i + Nat.dist i j) := by rw [pow_add]; ring
    _ ≤ 2^i * ρ^j := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ.le h1.le (by simp only [Nat.dist]; omega)) (by positivity)

/-- The first scales have weight of order `ρ ^ j`. -/
theorem near_quarter (h0 : 1/2 ≤ ρ) (h1 : ρ < 1) (j : ℕ) :
    ∑' i, ρ ^ Nat.dist i j / 4^i ≤ 2 * ρ^j := by
  have hρ : 0 < ρ := by linarith
  have hb (i : ℕ) : ρ ^ Nat.dist i j / 4^i ≤ (1/2:ℝ)^i * ρ^j := by
    rw [div_le_iff₀ (by positivity)]
    refine (near_le_two_pow h0 h1 i j).trans_eq ?_
    rw [mul_right_comm, ← mul_pow]
    norm_num
  have hs : Summable fun i : ℕ => (1/2:ℝ)^i * ρ^j := summable_geometric_two.mul_right _
  refine (hs.of_nonneg_of_le (fun i => by positivity) hb).tsum_le_tsum hb hs |>.trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_two]

/-- A delay costs a constant depending only on its length. -/
theorem average_delay (h0 : 1/2 ≤ ρ) (h1 : ρ < 1) (hf : ∀ i, 0 ≤ f i) (hC : ∀ i, |f i| ≤ C)
    (hB : ∀ i, f 0 ≤ B * 4^i * f i) (hB0 : 0 ≤ B) (m j : ℕ) :
    average ρ (fun i => f (i-m)) j ≤ (B * 4^m + 2^m) * average ρ f j := by
  have hρ : 0 < ρ := by linarith
  have hs := summable_average hρ.le h1 hC j
  have hs' : Summable fun i => ρ ^ Nat.dist i j * f (i-m) :=
    summable_average hρ.le h1 (fun i => hC (i-m)) j
  have hn (i : ℕ) : 0 ≤ ρ ^ Nat.dist i j * f i := mul_nonneg (by positivity) (hf i)
  rw [average, ← hs'.sum_add_tsum_nat_add m, add_mul]
  refine add_le_add ?_ ?_
  · rw [average, ← tsum_mul_left]
    refine (Finset.sum_le_sum fun i hi => ?_).trans ((hs.mul_left (B * 4^m)).sum_le_tsum
      (Finset.range m) fun i _ => mul_nonneg (by positivity) (hn i))
    have him := (Finset.mem_range.mp hi).le
    rw [Nat.sub_eq_zero_of_le him, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hB i).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) him) hB0) (hf i)
  · rw [average, ← tsum_mul_left]
    refine ((summable_nat_add_iff m).mpr hs').tsum_le_tsum (fun i => ?_) (hs.mul_left _)
    rw [Nat.add_sub_cancel, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hf i)
    have h2 : 1 ≤ 2^m * ρ^m := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    calc ρ ^ Nat.dist (i+m) j ≤ (2^m * ρ^m) * ρ ^ Nat.dist (i+m) j :=
          le_mul_of_one_le_left (by positivity) h2
      _ = 2^m * ρ^(m + Nat.dist (i+m) j) := by rw [pow_add]; ring
      _ ≤ 2^m * ρ ^ Nat.dist i j := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ.le h1.le (by simp only [Nat.dist]; omega)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
