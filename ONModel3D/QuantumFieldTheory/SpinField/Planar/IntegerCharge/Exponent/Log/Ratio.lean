module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Bracket

/-! Uniform logarithmic error on integer intervals. The additive
constant is absorbed into half of the permitted exponent error by
choosing a cutoff for the ratio of the radii alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open NonGaussian Scaling.Collision

variable {ν : State} {α Δ ε : ℝ}

private theorem length_error {r R : ℕ} (hr : 1 ≤ r) (hR : 1 ≤ R) :
    |(Real.logb 2 R - Real.logb 2 r) - ((Nat.log 2 R : ℝ) - Nat.log 2 r)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := log_radius hr
  obtain ⟨hl',hu'⟩ := log_radius hR
  exact abs_le.mpr ⟨by linarith only [hl',hu], by linarith only [hl,hu']⟩

theorem log_ratio_bound (hν : IsFreeBoundaryState betaChi ν) (he : Approx (excess ν) α)
    (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    |Real.logb 2 (relativeAmplitude ν R / relativeAmplitude ν r) +
      α * (Real.logb 2 R - Real.logb 2 r)| ≤ D + ε * (Real.logb 2 R - Real.logb 2 r) := by
  obtain ⟨C,hC,hinc⟩ := he ε hε
  obtain ⟨B,hB,hround⟩ := relative_round hν he
  refine ⟨2 * B + C + ε + |α|, by positivity, ?_⟩
  intro r R hr hle
  have hR := hr.trans hle
  have hl := length_error hr hR
  have hdiff := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hε.le
  have hmul := mul_le_of_le_one_right (abs_nonneg α) hl
  rw [← abs_mul] at hmul
  obtain ⟨h₁,h₂⟩ := abs_le.mp hmul
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp (hround r hr)
  obtain ⟨hR₁,hR₂⟩ := abs_le.mp (hround R hR)
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp (hinc _ _ (Nat.log_mono_right hle))
  rw [Real.logb_div (relative_pos hν hR).ne' (relative_pos hν hr).ne']
  exact abs_le.mpr ⟨by linarith only [hR₁,hr₂,hi₂,h₁,hdiff],
    by linarith only [hR₂,hr₁,hi₁,h₂,hdiff]⟩

private theorem cutoff (hε : 0 < ε) (D : ℝ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ r R : ℕ, 1 ≤ r → L * r ≤ R →
      D ≤ ε * (Real.logb 2 R - Real.logb 2 r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (D / ε)
  refine ⟨max 2 (2^n), le_max_left .., ?_⟩
  intro r R hr hle
  have h : 2^n * r ≤ R := (Nat.mul_le_mul_right r (le_max_right ..)).trans hle
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hu := Real.logb_le_logb_of_le one_lt_two (by positivity : 0 < (2:ℝ)^n * r)
    (by exact_mod_cast h : (2:ℝ)^n * r ≤ R)
  rw [Real.logb_mul (by positivity) hp.ne', Budget.logb_two_pow] at hu
  exact (div_le_iff₀' hε).mp (hn.le.trans (le_sub_iff_add_le.mpr hu))

theorem ratio_of_excess (hν : IsFreeBoundaryState betaChi ν) (he : Approx (excess ν) α) :
    RatioExponent ν α := by
  intro ε hε
  obtain ⟨D,_,hd⟩ := log_ratio_bound hν he (half_pos hε)
  obtain ⟨L,hL,hcut⟩ := cutoff (half_pos hε) D
  refine ⟨L,hL,?_⟩
  intro r R hr hle
  have hrr : r ≤ R := (Nat.le_mul_of_pos_left r (by omega : 0 < L)).trans hle
  have hR := hr.trans hrr
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hP : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have ht := div_pos hp hP
  have hq := div_pos (relative_pos hν hR) (relative_pos hν hr)
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hd r R hr hrr)
  have hc := hcut r R hr hle
  dsimp only
  rw [← Real.logb_le_logb one_lt_two (Real.rpow_pos_of_pos ht _) hq,
    ← Real.logb_le_logb one_lt_two hq (Real.rpow_pos_of_pos ht _),
    Real.logb_rpow_eq_mul_logb_of_pos ht, Real.logb_rpow_eq_mul_logb_of_pos ht,
    Real.logb_div hp.ne' hP.ne']
  exact ⟨by linarith only [hlo,hc], by linarith only [hhi,hc]⟩

/-- The simultaneous magnetic and excess estimates give the prescribed
uniform ratio. Monotonicity already suffices for the magnetic part. -/
theorem ratio (hν : IsFreeBoundaryState betaChi ν)
    (hm : Approx (Growth.History.mass ν) (3-2*Δ)) (he : Approx (excess ν) α) :
    RatioExponent ν α := by
  have _ := hm
  exact ratio_of_excess hν he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
