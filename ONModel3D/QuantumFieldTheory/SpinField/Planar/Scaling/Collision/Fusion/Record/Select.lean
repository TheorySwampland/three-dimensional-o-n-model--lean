module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Record.Ordinary
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! Select a tilted record of the ratio between the second-harmonic
amplitude and the ordinary density. The tilt may depend on the separation
of the two scales, while the constant in the bound stays fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Filter NonGaussian Threshold Budget Long.Range
open scoped Topology

variable {ν : State} {z : UnitFn} {D α : ℝ} {i j : ℕ}

/-- The base-two logarithm of the ratio b/a on a dyadic radius. -/
private noncomputable def relative (ν : State) (i : ℕ) : ℝ :=
  dyadicLog (B ν) i - (dyadicLog (boxSum ν) i - 3 * i)

private theorem relative_records
    (hs : Tendsto (fun n : ℕ => dyadicLog (boxSum ν) n / (n : ℝ)) atTop (𝓝 (3 / 2)))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      -(3 / 2 + ε) * n ≤ dyadicLog (B ν) n)
    (hα : 0 < α) : ∃ᶠ j in atTop, IsRecord (relative ν) (-α) j := by
  apply Budget.frequently_record
  intro c
  have h₁ := hs.eventually_lt_const (lt_add_of_pos_right (3 / 2 : ℝ) (show 0 < α / 4 by positivity))
  have h₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (c / (α / 2))
  obtain ⟨n, hn, hx, hc, hn'⟩ := ((hb (α / 4) (by positivity)).and_eventually
    (h₁.and (h₂.and (eventually_gt_atTop 0)))).exists
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hn')] at hx
  rw [div_lt_iff₀ (half_pos hα)] at hc
  refine ⟨n, ?_⟩
  unfold relative
  linarith only [hn, hx, hc]

private theorem ordinary_regular (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ k l : ℕ, k ≤ l → dyadicLog (boxSum ν) k - dyadicLog (boxSum ν) l ≤
      D - 11 / 8 * ((l : ℝ) - k)) (n : ℕ) :
    Charge.Regular (boxSum ν) (5/4) ((2 : ℝ) ^ (D + 7/4)) (2 ^ n) := by
  rw [show D + 7/4 = D + 1/2 + 5/4 by ring]
  apply Qualification.regular_of_log (boxSum_pos hν) (boxSum_mono hν) (by norm_num)
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  linarith only [hd k n hk, hkn]

/-- Maximize the smoothed amplitude at its own earlier witness.
Only the larger of the two scales must be a tilted record. -/
private theorem width_at_record (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ k l : ℕ, k ≤ l → dyadicLog (boxSum ν) k - dyadicLog (boxSum ν) l ≤
      D - 11 / 8 * ((l : ℝ) - k))
    (hα : α ≤ 1 / 8) (hr : IsRecord (relative ν) (-α) j) (hij : i ≤ j) :
    A ν (2 ^ j) * NearLeg.width ν (7/4) i ≤
      (2 : ℝ) ^ (D + α * ((j : ℝ) - i)) * (A ν (2 ^ i) * B ν (2 ^ j)) := by
  have hA (n : ℕ) : 0 < A ν (2 ^ n) := boxDensity_pos hν (by positivity)
  have hB : ∀ n, 0 < B ν n := Qualification.amplitude_pos hν
  have hl (n : ℕ) : Real.logb 2 (A ν (2 ^ n)) = dyadicLog (boxSum ν) n - 3 * n :=
    Qualification.log_density hν n
  obtain ⟨k, hk, _, he⟩ := dyadicWeight_witness hB (7/4) i
  have hw : Real.logb 2 (NearLeg.width ν (7/4) i) =
      7/4 * ((k : ℝ) - i) + dyadicLog (B ν) k :=
    (congrArg (Real.logb 2) he).trans (log_dyadic_term hB _ _ _)
  have hp := NearLeg.width_pos hν (7/4) i
  apply (Real.logb_le_logb one_lt_two (mul_pos (hA j) hp)
    (mul_pos (by positivity) (mul_pos (hA i) (hB _)))).mp
  rw [Real.logb_mul (hA j).ne' hp.ne',
    Real.logb_mul (by positivity) (mul_pos (hA i) (hB _)).ne',
    Real.logb_mul (hA i).ne' (hB _).ne', Real.logb_rpow two_pos (by norm_num), hl, hl, hw]
  have hr' := hr k (hk.trans hij)
  unfold relative at hr'
  have hki := mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr (Nat.cast_le.mpr hk :
    (k : ℝ) ≤ i))
  change _ ≤ _ + (_ + dyadicLog (B ν) j)
  linarith only [hd k i hk, hr', hki]

private theorem good_at_record (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ k l : ℕ, k ≤ l → dyadicLog (boxSum ν) k - dyadicLog (boxSum ν) l ≤
      D - 11 / 8 * ((l : ℝ) - k))
    (hα : α ≤ 1 / 8) (hr : IsRecord (relative ν) (-α) j) (hij : i ≤ j)
    (hgap : α * ((j : ℝ) - i) ≤ 1) :
    Good ν ((2 : ℝ) ^ (D + 7/4)) i j := by
  have hA (n : ℕ) : 0 < A ν (2 ^ n) := boxDensity_pos hν (by positivity)
  have hB : ∀ n, 0 < B ν n := Qualification.amplitude_pos hν
  refine ⟨ordinary_regular hν hd i, ordinary_regular hν hd j, ?_, ?_⟩
  · have hw := width_at_record hν hd hα hr le_rfl
    rw [sub_self, mul_zero, add_zero, mul_left_comm _ (A ν (2 ^ j)),
      mul_le_mul_iff_right₀ (hA j)] at hw
    apply (regular_iff_weight (by positivity)).mpr
    refine (weight_le_dyadicWeight hB (Qualification.amplitude_antitone hν)
      (by norm_num : (0 : ℝ) ≤ 7 / 4) j).trans ?_
    rw [add_comm D, Real.rpow_add two_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · refine (width_at_record hν hd hα hr hij).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith only [hgap])) (mul_pos (hA i) (hB _)).le

/-- A power lower bound on an unbounded set of charge radii for each
positive loss suffices. The same constant works for every dyadic gap. -/
theorem records_of_lower (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4)))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      -(3 / 2 + ε) * n ≤ dyadicLog (B ν) n) : Records ν := by
  obtain ⟨D, hD, hvar⟩ := ordinary_bounds h hg (by norm_num : (0 : ℝ) < 1 / 8)
  have hd (k l : ℕ) (hkl : k ≤ l) :
      dyadicLog (boxSum ν) k - dyadicLog (boxSum ν) l ≤ D - 11 / 8 * ((l : ℝ) - k) := by
    linarith only [(abs_le.mp (hvar k l hkl)).1]
  refine ⟨(2 : ℝ) ^ (D + 7/4), Real.one_le_rpow one_le_two (by positivity),
    fun d hd' => frequently_atTop.mpr fun m => ?_⟩
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let α := min (1 / 8) (1 / (d : ℝ))
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hgap : α * (d : ℝ) ≤ 1 := (le_div_iff₀ hd0).mp (min_le_right _ _)
  obtain ⟨j, hj, hr⟩ :=
    frequently_atTop.mp (relative_records (ordinary_slope h hg) hb hα) (m + d)
  refine ⟨j - d, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : d ≤ j)]
  apply good_at_record h.free hd (min_le_left _ _) hr (Nat.sub_le j d)
  rw [Nat.cast_sub (by omega : d ≤ j), sub_sub_cancel]
  exact hgap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
