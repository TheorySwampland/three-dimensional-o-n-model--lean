module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the moment order before choosing any of the numerical
constants in a moment bound. The magnetic cardinality enters the
second term only. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance

open Filter Budget.Trial.Magnetic
open Signs.Tail

variable {c d s N H : ℝ} {r K : ℕ}

theorem order (hd : 2*c < d) (K : ℕ) :
    ∃ r : ℕ, (c*2 + -d) * ((2^r:ℕ):ℝ) < -(K:ℝ) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((K:ℝ) / (d-2*c)) (one_lt_two (α := ℝ))
  refine ⟨r,?_⟩
  have h := (div_lt_iff₀ (sub_pos.mpr hd)).mp hr
  push_cast
  linarith only [h]

theorem moment (hr : (c*2 + -d) * ((2^r:ℕ):ℝ) < -(K:ℝ)) (H : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {v b : ℝ}, 0 < v → 1/v ≤ H*N^c → 0 ≤ b → b ≤ H*N^(-d) →
      ((8/v)^2*b)^(2^r) ≤ (1/N^K)/2 := by
  filter_upwards [smaller hr (2 * ((8*H)^2 * H)^(2^r)),eventually_gt_atTop 0] with N h hn
  intro v b hv hv' hb hb'
  have hw : 8/v ≤ (8*H)*N^c := by
    simpa only [← mul_div_assoc,mul_one,← mul_assoc] using mul_le_mul_of_nonneg_left hv'
      (by norm_num : (0:ℝ) ≤ 8)
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ (8/v)^2*b)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hw 2) hb' hb (by positivity)) _).trans ?_
  rw [mul_pow (8*H),← Real.rpow_mul_natCast hn.le,Nat.cast_ofNat,mul_mul_mul_comm,
    ← Real.rpow_add hn,mul_pow,← Real.rpow_mul_natCast hn.le]
  rw [Real.rpow_neg hn.le,Real.rpow_natCast,← one_div] at h
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (by rwa [← mul_assoc])

theorem clipping (hs : 0 < s) (hH : 0 ≤ H) (c e : ℝ) (K : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : Finset Tag), (L.card:ℝ) ≤ N^e → ∀ {v : ℝ},
      0 < v → 1/v ≤ H*N^c →
        (8/v) * (4 * L.card * rate (cutoff s N)) ≤ (1/N^K)/2 := by
  filter_upwards [rate_power hs (by positivity : 0 ≤ 32*H) (c+e+K),
    eventually_gt_atTop 0] with N h hn
  intro L hl v hv hv'
  have hw : 8/v ≤ (8*H)*N^c := by
    simpa only [← mul_div_assoc,mul_one,← mul_assoc] using mul_le_mul_of_nonneg_left hv'
      (by norm_num : (0:ℝ) ≤ 8)
  have he := rate_nonneg (cutoff s N)
  refine (mul_le_mul hw (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4)) he)
    (by positivity) (by positivity)).trans ?_
  rw [div_right_comm,le_div_iff₀ (by positivity)]
  rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_natCast] at h
  exact le_trans (le_of_eq (by ring)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance
