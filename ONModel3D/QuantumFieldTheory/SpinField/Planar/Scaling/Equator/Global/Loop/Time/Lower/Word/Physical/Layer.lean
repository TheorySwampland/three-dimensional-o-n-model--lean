module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Period
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prices with a two-sided power bound

At layer j, both powers of the width cost at most a fixed multiple
of (3/2)^j. The bulk term therefore has ratio 3/4, and the end term
can be summed up to the actual last layer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open Filter Real Set
open Window.Pulse
open Window.Pulse.Layer
open scoped Topology

namespace Fee

variable {α A ε T : ℝ} {G : ℝ → ℝ} {m : ℤ}

private theorem base_bound (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    (2:ℝ)^α ≤ 3/2 := by
  refine (rpow_le_rpow_of_exponent_le one_le_two
    (by linarith only [ha.2] : α ≤ 1/2)).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
  rw [← rpow_mul_natCast zero_le_two]
  norm_num

private theorem width_bound (hε : ε ∈ Ioo (0:ℝ) (1/8))
    (hm : (2:ℝ)^m ≤ √(ε/(2-ε))) (hl : √ε ≤ 4*(2:ℝ)^m) (j : ℕ) :
    √ε/2 * 2^j ≤ width m j ∧ width m j ≤ 2 * 2^j := by
  have he : ε/(2-ε) ≤ 1 :=
    (div_le_one (by linarith only [hε.2] : 0 < 2-ε)).mpr (by linarith only [hε.2])
  have ht := hm.trans (show √(ε/(2-ε)) ≤ 1 by simpa using sqrt_le_sqrt he)
  rw [width,span,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity),
    mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)⟩

private theorem powers (ha : α ∈ Ioo (0:ℝ) (1/64)) (hε : ε ∈ Ioo (0:ℝ) (1/8))
    (hm : (2:ℝ)^m ≤ √(ε/(2-ε))) (hl : √ε ≤ 4*(2:ℝ)^m) (j : ℕ) :
    width m j ^ α + width m j ^ (-α) ≤ 4 * (√ε)^(-α) * (3/2:ℝ)^j := by
  have hp := sqrt_pos.mpr hε.1
  have hu : √ε ≤ 1 := by simpa using sqrt_le_sqrt (hε.2.le.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  have hv : 1 ≤ (√ε)^(-α) := by
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_ge hp hu (neg_nonpos.mpr ha.1.le)
  obtain ⟨h₁,h₂⟩ := width_bound hε hm hl j
  have h₀ : 1 ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  have hw := rpow_le_rpow (show 0 ≤ width m j by
    unfold width
    exact mul_nonneg (by positivity) (span_pos _).le) h₂ ha.1.le
  rw [mul_rpow zero_le_two (pow_nonneg zero_le_two _), ← rpow_natCast_mul zero_le_two,
    mul_comm (j : ℝ), rpow_mul_natCast zero_le_two] at hw
  have h₃ := base_bound ha
  have hh := hw.trans (mul_le_mul (h₃.trans (by norm_num : (3:ℝ)/2 ≤ 2))
    (pow_le_pow_left₀ (rpow_nonneg zero_le_two _) h₃ j) (by positivity) zero_le_two)
  have he : √ε/2 ≤ width m j :=
    (le_mul_of_one_le_right (by positivity) h₀).trans h₁
  have hi := rpow_le_rpow_of_nonpos (by positivity) he (neg_nonpos.mpr ha.1.le)
  rw [div_rpow hp.le zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul] at hi
  have hj := hi.trans (mul_le_mul_of_nonneg_left
    (h₃.trans (by norm_num : (3:ℝ)/2 ≤ 2)) (rpow_nonneg hp.le _))
  have hq : 1 ≤ (3/2:ℝ)^j := one_le_pow₀ (by norm_num)
  linarith only [hh,hj,mul_le_mul_of_nonneg_right hv (zero_le_one.trans hq),
    mul_le_mul_of_nonneg_left hq (zero_le_one.trans hv)]

private theorem item (ha : α ∈ Ioo (0:ℝ) (1/64)) (hε : ε ∈ Ioo (0:ℝ) (1/8))
    (ht : 0 < T) (hA : 0 ≤ A)
    (hg : ∀ i : ℤ, G (2*2^i) ≤ A * ((2*2^i)^α + (2*2^i)^(-α)))
    (hm : (2:ℝ)^m ≤ √(ε/(2-ε))) (hl : √ε ≤ 4*(2:ℝ)^m) (j : ℕ) :
    (ε + span j / T) * G (width m j) / width m j ≤
      8 * (A * ε^((1-α)/2)) * (3/4:ℝ)^j +
      16 * (A * (√ε)^(-α) / √ε) / T * (3/2:ℝ)^j := by
  have he := hε.1
  have hs := sqrt_pos.mpr he
  have hh := span_pos j
  have hwidth := (width_bound hε hm hl j).1
  have hw : G (width m j) ≤ A * (4 * (√ε)^(-α) * (3/2:ℝ)^j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (powers ha hε hm hl j) hA)
    rw [width_eq]
    exact hg _
  have hr : 0 < √ε/2 * 2^j := by positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
    (hr.le.trans hwidth)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) hr hwidth).trans_eq ?_
  have hu : ε^((1-α)/2) = √ε * (√ε)^(-α) := by
    rw [sqrt_eq_rpow,← rpow_mul he.le,← rpow_add he]
    congr 1
    ring
  rw [hu, show (3/4:ℝ)^j = (3/2:ℝ)^j / 2^j by rw [← div_pow]; congr 1; norm_num]
  unfold span
  conv_lhs => lhs; lhs; lhs; rw [← sq_sqrt he.le]
  field_simp
  ring

/-- The total interior loss consists of a length-independent term and one terminal error. -/
theorem bound (ha : α ∈ Ioo (0:ℝ) (1/64)) (hε : ε ∈ Ioo (0:ℝ) (1/8))
    (ht : 0 < T) (hA : 0 ≤ A)
    (hg : ∀ i : ℤ, G (2*2^i) ≤ A * ((2*2^i)^α + (2*2^i)^(-α)))
    (hm : (2:ℝ)^m ≤ √(ε/(2-ε))) (hl : √ε ≤ 4*(2:ℝ)^m) (J : ℕ) :
    fee G ε T m J ≤ 32*A*ε^((1-α)/2) +
      32 * (A * (√ε)^(-α) / √ε) / T * (3/2:ℝ)^(J+1) := by
  have hs : ∑ j ∈ Finset.range (J+1), (3/4:ℝ)^j ≤ 4 := by
    linarith only [geom_sum_mul (3/4:ℝ) (J+1),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (J+1)]
  have ht' : ∑ j ∈ Finset.range (J+1), (3/2:ℝ)^j ≤ 2 * (3/2:ℝ)^(J+1) := by
    linarith only [geom_sum_mul (3/2:ℝ) (J+1)]
  have hp := hε.1
  refine (Finset.sum_le_sum (s := Finset.range (J+1))
    (fun j _ => item ha hε ht hA hg hm hl j)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
    (mul_le_mul_of_nonneg_left ht' (by positivity))).trans_eq (by ring)

end Fee

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
