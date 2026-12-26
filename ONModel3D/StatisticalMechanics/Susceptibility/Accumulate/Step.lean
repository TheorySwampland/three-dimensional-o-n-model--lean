module

public import ONModel3D.StatisticalMechanics.Susceptibility.Accumulate.Shell

/-! The reciprocal increment in growth (2). If the amplitude is already
large, the reciprocal itself gives the bound. Otherwise the cubic term
in the mask envelope can be absorbed in the quadratic term. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate

open Filter
open QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop (sink)
open Mask (G amplitude density)
open Moment (X)
open Power (X_pos)

variable {A C : ℝ} {r : ℕ}

theorem large_step (hr : 1 ≤ r) (ha : 1 ≤ amplitude r) :
    (X (3*r))⁻¹ - (X (6*r))⁻¹ ≤ rate r := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hq := Real.rpow_pos_of_pos hp (3/2 : ℝ)
  have hu : (r:ℝ)^(3/2 : ℝ) ≤ X r := (one_le_div hq).mp ha
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hr : (1:ℝ) ≤ r)
  refine (sub_le_self _ (inv_nonneg.mpr (X_pos _).le)).trans ?_
  refine (inv_anti₀ hq (hu.trans (X_mono (by omega : r ≤ 3*r)))).trans ?_
  rw [← one_div, rate]
  exact div_le_div_of_nonneg_right (by linarith only [hl]) hq.le

theorem small_step (hC : 0 < C) (hr : 1 ≤ r) (ha : amplitude r ≤ 1)
    (he : G (sink r) ≤
      C * (density r * amplitude r * (1 + Real.log r) + density r ^ 2 * X r)) :
    (X (3*r))⁻¹ - (X (6*r))⁻¹ ≤ 5832 * C * rate r := by
  rw [inv_sub_inv (X_pos _).ne' (X_pos _).ne', div_le_iff₀ (mul_pos (X_pos _) (X_pos _))]
  have hX : X r ^ 2 ≤ X (3*r) * X (6*r) := by
    rw [sq]
    exact mul_le_mul (X_mono (by omega)) (X_mono (by omega)) (X_pos _).le (X_pos _).le
  have hn := rate_nonneg hr
  calc
    _ ≤ 5832 * (r:ℝ)^3 * G (sink r) := shell hr
    _ ≤ 5832 * (r:ℝ)^3 *
        (C * (density r * amplitude r * (1 + Real.log r) + density r ^ 2 * X r)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 5832 * C * ((r:ℝ)^3 *
        (density r * amplitude r * (1 + Real.log r) + density r ^ 2 * X r)) := by ring
    _ ≤ 5832 * C * (X r ^ 2 * rate r) :=
      mul_le_mul_of_nonneg_left (small hr ha) (by positivity)
    _ = 5832 * C * rate r * X r ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

theorem rate_le (hA : A < 3/2) (hr : 1 ≤ r) :
    rate r ≤ (2 + 1 / (3/2 - A)) / (r:ℝ)^A := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδ := sub_pos.mpr hA
  have h₁ := Real.log_le_rpow_div hp.le hδ
  have h₂ := Real.one_le_rpow (Nat.one_le_cast.mpr hr : (1:ℝ) ≤ r) hδ.le
  have ht : 2 + Real.log r ≤ (2 + 1 / (3/2 - A)) * (r:ℝ)^(3/2 - A) := by
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    linarith only [h₁, h₂]
  rw [rate, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (r:ℝ)^A)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hp, sub_add_cancel]

theorem difference (he : Mask.Envelope) (hA : A < 3/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop,
      (X (3*r))⁻¹ - (X (3*(2*r)))⁻¹ ≤ D / (r:ℝ)^A := by
  obtain ⟨C,hC,h⟩ := he
  have hδ := sub_pos.mpr hA
  refine ⟨max 1 (5832*C) * (2 + 1 / (3/2 - A)), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with r h' hr
  rw [show 3*(2*r) = 6*r by ring, mul_div_assoc]
  have hn := rate_nonneg hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_le hA hr) (by positivity))
  rcases le_total 1 (amplitude r) with ha | ha
  · exact (large_step hr ha).trans (le_mul_of_one_le_left hn (le_max_left _ _))
  exact (small_step hC hr ha h').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate
