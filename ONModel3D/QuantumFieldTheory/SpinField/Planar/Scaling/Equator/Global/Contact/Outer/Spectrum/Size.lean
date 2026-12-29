module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Spectrum.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Large spectral thresholds compared with digit depth

Above twice the logarithm of the dimension, counting all rows is enough.
Below that level the geometric angular error absorbs a polynomial in the
threshold for all sufficiently fine resolutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum

open Matrix Real Filter Prior.Volume
open UniqueCFT.Entropy
open Plane (block data sample)

theorem count {n k : ℕ} {Z A B : Finset Sweep.Site} {L : ℝ}
    (hl : 2 * log ((2:ℝ) ^ (A.card * k)) ≤ L) :
    average n k Z A B L ≤ exp (-(L/2)) := by
  have hs {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℝ) (h : ρ.PosSemidef)
      (hc : (Fintype.card ι : ℝ) = 2 ^ (A.card * k)) :
      loss ρ h L ≤ exp (-(L/2)) := by
    have hb : loss ρ h L ≤ ∑ _i : ι, exp (-L) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · exact hi.le
      exact (exp_pos _).le
    refine hb.trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,
      ← exp_log (show 0 < (2:ℝ) ^ (A.card*k) by positivity), ← exp_add]
    exact exp_le_exp.mpr (by linarith only [hl])
  unfold average
  refine (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
    (hs _ _ (card_pattern k A)) (weight_nonneg (data (sample n)) z))).trans_eq ?_
  rw [← Finset.sum_mul,sum_weight,one_mul]

theorem fine (n N : ℕ) (p : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → L ≤ 2 * log ((2:ℝ) ^ (N*k)) →
      2 * defect n k ^ 2 ≤ 1 / L^p := by
  obtain ⟨m, hm⟩ := exists_nat_gt p
  let r := 9 * (rate n * (2 * π))
  let C := 2 * (N:ℝ) * log 2
  have hc : 0 ≤ C := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one m (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul (8 * r^2 * C^m)
  rw [mul_zero] at ht
  have hs := (Prior.Amplitude.Schmidt.half_limit r).abs
  rw [abs_zero] at hs
  filter_upwards [hs.eventually_le_const one_pos, ht.eventually_le_const one_pos] with k hk hk'
  intro L hL h
  have h0 := zero_lt_one.trans_le hL
  have h1 : L ≤ C * k := by
    rw [log_pow] at h
    push_cast at h
    unfold C
    linarith only [h]
  have h2 : L ^ p ≤ (C * k)^m := by
    refine (rpow_le_rpow_of_exponent_le hL hm.le).trans ?_
    rw [rpow_natCast]
    exact pow_le_pow_left₀ h0.le h1 m
  have he : defect n k ^ 2 ≤ 4 * r^2 * (1/2:ℝ)^k := by
    rw [defect_eq]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le hk) 2
    rw [sq_abs,mul_pow,sq_abs,mul_pow] at h3
    have h4 : ((1/2:ℝ)^k)^2 ≤ (1/2:ℝ)^k := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    change (exp (r * (1/2:ℝ)^k) - 1)^2 ≤ _
    linarith only [h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg r)]
  rw [le_div_iff₀ (rpow_pos_of_pos h0 _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two) h2
    (rpow_nonneg h0.le _) (by positivity)).trans ?_
  rw [mul_pow]
  refine le_trans ?_ hk'
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum
end
