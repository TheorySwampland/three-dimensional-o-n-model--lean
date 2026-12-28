module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Upper bound for the cost of a magnetic trial

All answer densities are at least one half. Their squared differences
sum to four times the squared difference of the two means. The clipping
loss can be bounded at any prescribed even order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset
open Budget.Trial

private theorem delta_upper {p q : ℝ} (hp : 0 < p) (hq : 1 / 2 ≤ q) :
    Substitute.delta p q ≤ 2 * (p - q)^2 := by
  have hq' : 0 < q := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hq')
  rw [Real.log_div hp.ne' hq'.ne'] at hl
  calc
    _ ≤ p * (p/q - 1) - p + q :=
      by unfold Substitute.delta; linarith only [mul_le_mul_of_nonneg_left hl hp.le]
    _ = (p - q)^2 / q := by field_simp; ring
    _ ≤ 2 * (p - q)^2 := by
      rw [div_le_iff₀ hq']
      linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (p-q))]

theorem bit_upper {u w : Fin 2 → ℝ} (hu : ∀ i, |u i| ≤ 1 / 4)
    (hw : ∀ i, |w i| ≤ 1 / 4) :
    Substitute.bitCost u w ≤ 2 * ∑ i, (u i - w i)^2 := by
  have hs := sum_le_sum (s := univ) fun y _ =>
    delta_upper (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (Relay.law_bound hu y).1)
      (Relay.law_bound hw y).1
  have he : (∑ y, (Relay.law u y - Relay.law w y)^2) = 4 * ∑ i, (u i - w i)^2 := by
    rw [Relay.sum_bit]
    simp [Relay.law, Fin.sum_univ_two, Relay.answer, Relay.sign]
    ring
  rw [← Finset.mul_sum,he] at hs
  unfold Substitute.bitCost
  linarith only [hs]

theorem clip_power (v : SpinSpace 2) (i : Fin 2) (k : ℕ) :
    (Relay.clipped v i - v i)^2 ≤ (4 * ‖v‖)^(2*(k+1)) := by
  rcases le_total ‖v‖ (1/4) with h|h
  · rw [Relay.clipped_small v h,sub_self,zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  have hi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have he : |Relay.clipped v i - v i| ≤ 4 * ‖v‖ :=
    (abs_sub _ _).trans (by linarith [Relay.abs_clipped v i])
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 4 * ‖v‖) (by omega))

theorem three_terms (a b c d : ℝ) :
    (a-b)^2 ≤ 3 * ((c-d)^2 + (a-c)^2 + (b-d)^2) := by
  nlinarith only [sq_nonneg ((c-d) - (a-c)), sq_nonneg ((c-d) + (b-d)),
    sq_nonneg ((a-c) + (b-d))]

theorem average (F : Finset Site) (a : ℝ) (f : Site → ℝ) :
    (a / F.card * ∑ x ∈ F, f x)^2 ≤ a^2 * ∑ x ∈ F, (f x)^2 / (F.card:ℝ) := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  have hp : (F.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  rw [mul_pow, ← Finset.sum_div]
  have hs : (∑ x ∈ F, f x)^2 ≤ (F.card:ℝ) * ∑ x ∈ F, f x ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) f
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
