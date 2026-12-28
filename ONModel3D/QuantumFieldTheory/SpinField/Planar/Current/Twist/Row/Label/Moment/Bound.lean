module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Close the second moment using a higher joint moment. The first
moment is used on the ordinary bridge and the zeroth moment on the
paired chains. No bound on the total ordinary response is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain
open Finset

variable {I E α : Type} {q : I → ℝ} {M C w : ℝ} {m : ℕ}

def timePower (q : I → ℝ) (Y : Finset α) (P : α → I) (M : ℝ) (m : ℕ) (r : I → ℝ) :=
  (clock q Y P r / M)^m

theorem continuous_power (q : I → ℝ) (Y : Finset α) (P : α → I) (M : ℝ) (m : ℕ) :
    Continuous (timePower q Y P M m) :=
  ((continuous_clock q Y P).div_const M).pow m

theorem clock_nonneg (Y : Finset α) (P : α → I) {r : I → ℝ} (hr : r ≤ q) :
    0 ≤ clock q Y P r := sum_nonneg fun _ _ => sub_nonneg.mpr (hr _)

theorem power_nonneg (Y : Finset α) (P : α → I) (hM : 0 ≤ M) (m : ℕ)
    {r : I → ℝ} (hr : r ≤ q) : 0 ≤ timePower q Y P M m r :=
  pow_nonneg (div_nonneg (clock_nonneg _ _ hr) hM) _

theorem bridge_square (hm : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ x + x^m := by
  rcases le_total x 1 with h|h
  · exact (pow_le_of_le_one hx h (by decide : (2:ℕ) ≠ 0)).trans
      (le_add_of_nonneg_right (pow_nonneg hx _))
  exact (pow_le_pow_right₀ h hm).trans (le_add_of_nonneg_left hx)

theorem paired_square (hm : 3 ≤ m) (hC : 1 ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    2*C*x^2 ≤ (2*C)^3 + x^m := by
  have hc : 1 ≤ 2*C := by linarith only [hC]
  rcases le_total x (2*C) with h|h
  · rw [pow_succ' (2*C) 2]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) (zero_le_one.trans hc)).trans
      (le_add_of_nonneg_right (pow_nonneg hx _))
  refine le_add_of_nonneg_of_le (pow_nonneg (zero_le_one.trans hc) _) ?_
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    ((pow_succ' x 2).ge.trans (pow_le_pow_right₀ (hc.trans h) hm))

def price (C : ℝ) := 1 + 2*C + (2*C)^3

theorem price_pos (hc : 1 ≤ C) : 0 < price C := by
  have hc' := zero_lt_one.trans_le hc
  unfold price
  positivity

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
    (D : Finset α) (P : α → I) (y v : I)

def base (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)
    (y v : I) (M w : ℝ) :=
  diagonal G q D P y v / 2 / M + w * pairs G q D P y v

def budget (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)
    (y v : I) (M w : ℝ) :=
  base G q D P y v M w + w * coupled G q D P y v (timePower q D P M 2)

theorem ordinary_square (hq : 0 ≤ q) (hM : 0 < M) (hm : 2 ≤ m) :
    second G q D P y v / M^2 ≤ diagonal G q D P y v / 2 / M +
      see G q y v (timePower q D P M m) := by
  have ht := see_mono G hq y v (continuous_power q D P M 2)
    (((continuous_clock q D P).div_const M).add (continuous_power q D P M m))
    (fun _ _ hr => bridge_square hm (div_nonneg (clock_nonneg D P hr) hM.le))
  change see G q y v (timePower q D P M 2) ≤
    see G q y v (fun r => clock q D P r / M + timePower q D P M m r) at ht
  rw [see_add G y v hq ((continuous_clock q D P).div_const M) (continuous_power q D P M m)] at ht
  have he : see G q y v (fun r => clock q D P r / M) = diagonal G q D P y v / 2 / M := by
    rw [← first_moment G q D P y v hq, see, see, integral_div]
  rw [he] at ht
  have hh : see G q y v (timePower q D P M 2) = second G q D P y v / M^2 := by
    simp only [timePower, see, second, div_pow, integral_div]
  rwa [hh] at ht

set_option maxHeartbeats 480000 in
theorem coupled_square (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 0 < M)
    (hm : 3 ≤ m) (hC : 1 ≤ C) :
    2*C * coupled G q D P y v (timePower q D P M 2) ≤
      (2*C)^3 * pairs G q D P y v + coupled G q D P y v (timePower q D P M m) := by
  have he : coupled G q D P y v (fun _ => (2*C)^3) = (2*C)^3 * pairs G q D P y v := by
    rw [← coupled_one G q D P y v hq hu, ← coupled_scale]
    simp only [mul_one]
  have hf : Continuous (fun r => 2*C * timePower q D P M 2 r) :=
    continuous_const.mul (continuous_power q D P M 2)
  have hg : Continuous (fun r => (2*C)^3 + timePower q D P M m r) :=
    continuous_const.add (continuous_power q D P M m)
  have hu' := coupled_mono G D P y v hq hf hg
    (fun _ _ hr => paired_square hm hC (div_nonneg (clock_nonneg D P hr) hM.le))
  have ht := coupled_add G D P y v hq
    (F := fun _ => (2*C)^3) continuous_const (continuous_power q D P M m)
  exact ((coupled_scale G D P y v q (2*C) (timePower q D P M 2)).symm.trans_le hu').trans_eq
    (ht.trans (congrArg (· + coupled G q D P y v (timePower q D P M m)) he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
