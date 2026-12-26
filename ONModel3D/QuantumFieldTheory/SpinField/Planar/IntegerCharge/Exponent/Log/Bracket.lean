module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Basic

/-! Interpolate between consecutive dyadic radii. After removing the
volume factor, the relative amplitude is decreasing. Thus only one
increment of the dyadic excess enters the rounding error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open NonGaussian Scaling.Collision
open Threshold (boxSum_pos boxSum_mono)
open Qualification (amplitude_pos amplitude_antitone)

variable {ν : State} {α : ℝ} {r R : ℕ}

theorem log_radius (hR : 1 ≤ R) :
    (Nat.log 2 R : ℝ) ≤ Real.logb 2 R ∧ Real.logb 2 R ≤ (Nat.log 2 R : ℝ) + 1 := by
  rw [← Real.natFloor_logb_natCast, Nat.cast_two]
  exact ⟨Nat.floor_le (Real.logb_nonneg one_lt_two (by exact_mod_cast hR)),
    (Nat.lt_floor_add_one _).le⟩

private theorem adjusted_anti (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r) (hle : r ≤ R) :
    Real.logb 2 (relativeAmplitude ν R) - 3 * Real.logb 2 R ≤
      Real.logb 2 (relativeAmplitude ν r) - 3 * Real.logb 2 r := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hP : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hle)
  have hm := Real.logb_le_logb_of_le one_lt_two (boxSum_pos hν _) (boxSum_mono hν hle)
  have ha := Real.logb_le_logb_of_le one_lt_two (amplitude_pos hν _) (amplitude_antitone hν hle)
  have hx := boxSum_pos hν r
  have hX := boxSum_pos hν R
  rw [relativeAmplitude, relativeAmplitude, Growth.secondAmplitude_eq,
    Real.logb_div (amplitude_pos hν R).ne' (by positivity),
    Real.logb_div (amplitude_pos hν r).ne' (by positivity),
    Real.logb_div hX.ne' (by positivity), Real.logb_div hx.ne' (by positivity),
    Real.logb_pow 2 (R : ℝ) 3, Real.logb_pow 2 (r : ℝ) 3, Nat.cast_ofNat]
  linarith only [hm, ha]

theorem relative_bracket (hν : IsFreeBoundaryState betaChi ν) (hR : 1 ≤ R) :
    -excess ν (Nat.log 2 R + 1) - 3 ≤ Real.logb 2 (relativeAmplitude ν R) ∧
      Real.logb 2 (relativeAmplitude ν R) ≤ -excess ν (Nat.log 2 R) + 3 := by
  have lo := adjusted_anti hν hR (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  have hi := adjusted_anti hν (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
    (Nat.pow_log_le_self 2 (by omega : R ≠ 0))
  rw [log_relative hν, Nat.cast_pow, Nat.cast_two, Budget.logb_two_pow, Nat.cast_succ] at lo
  rw [log_relative hν, Nat.cast_pow, Nat.cast_two, Budget.logb_two_pow] at hi
  obtain ⟨hl,hu⟩ := log_radius hR
  constructor
  · linarith only [lo, hl]
  · linarith only [hi, hu]

theorem relative_round (hν : IsFreeBoundaryState betaChi ν) (he : Approx (excess ν) α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℕ, 1 ≤ R →
      |Real.logb 2 (relativeAmplitude ν R) + excess ν (Nat.log 2 R)| ≤ B := by
  obtain ⟨C,hC,h⟩ := he 1 one_pos
  refine ⟨C + |α| + 4, by positivity, fun R hR => ?_⟩
  obtain ⟨hl,hu⟩ := relative_bracket hν hR
  have hi := (abs_le.mp (h (Nat.log 2 R) _ (Nat.le_succ _))).2
  rw [Nat.cast_succ] at hi
  exact abs_le.mpr ⟨by linarith only [hi,hl,le_abs_self α],
    by linarith only [hu,hC,abs_nonneg α]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
