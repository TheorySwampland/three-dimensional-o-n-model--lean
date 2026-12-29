module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Iteration
import Mathlib.Tactic.Linarith

/-! Iteration of the moving estimates starting on a single sequence
of inner radii. At each fixed magnification the threshold belongs to
this sequence. Once selected, the inner radius is fixed for every
later dyadic step. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Origin

open Filter

variable {α ζ : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ} {S : ℕ → ℝ}

def Start (α : ℝ) (d : ℝ → ℝ) (m C : ℝ → ℝ → ℝ) (S : ℕ → ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ᶠ i in atTop,
    history α d m (S i) k ≤ A ∧ c ≤ pair d C (S i) k

theorem weighted (hS : Tendsto S atTop atTop) (hα : 0 < α)
    (hc : Comparison α d m C) (hm : Moving α d m C) (hs : Start α d m C S) (hζ : 0 < ζ) :
    ∃ c > (0 : ℝ), ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ i : ℕ in atTop, ∀ j : ℕ,
      c * ((2 : ℝ)^j)^(-ζ) ≤ pair d C (S i) (k+j) := by
  obtain ⟨σ, hασ, hσ⟩ := exists_between
    (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) (neg_neg_of_pos hα))
  have hσ₀ := (Real.rpow_pos_of_pos two_pos _).trans hασ
  obtain ⟨ρ, hlo, hρ⟩ := exists_between (max_lt hσ
    (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) (neg_neg_of_pos hζ)))
  obtain ⟨hσρ, hζρ⟩ := max_lt_iff.mp hlo
  obtain ⟨B₀, hB₀, hg⟩ := hm.contraction hc hασ.le
  obtain ⟨A, _, c, hc₀, hstart⟩ := hs
  let B := max (B₀ / σ) (A / c)
  have hB : 0 < B := lt_max_of_lt_left (div_pos hB₀ hσ₀)
  have hb : B₀ ≤ σ * B := (div_le_iff₀' hσ₀).mp (le_max_left ..)
  have ha : A ≤ B * c := (div_le_iff₀ hc₀).mp (le_max_right ..)
  have he := hm.increment hc (div_pos (sub_pos.mpr hρ) hB)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hg.and he)
  obtain ⟨k, hk, hkn, hs⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((eventually_ge_atTop n).and hstart)).exists
  refine ⟨c, hc₀, k, hk, ?_⟩
  filter_upwards [hs, hS.eventually_ge_atTop 1] with i hr hr₁ j
  let r := S i
  suffices hchain : history α d m r (k+j) ≤ B * pair d C r (k+j) ∧
      c * ((2 : ℝ)^(-ζ))^j ≤ pair d C r (k+j) by
    rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    exact hchain.2
  induction j with
  | zero =>
    rw [Nat.add_zero, pow_zero, mul_one]
    exact ⟨hr.1.trans (ha.trans (mul_le_mul_of_nonneg_left hr.2 hB.le)), hr.2⟩
  | succ j ih =>
    obtain ⟨hg', he'⟩ := hn (k+j) (hkn.trans (Nat.le_add_right ..))
    have hL := hc.pair_nonneg hr₁ (k+j)
    obtain ⟨hn, hp⟩ := step hB hσ₀.le hσρ.le hρ hb hL (hg' r hr₁) (he' r hr₁) ih.1
    refine ⟨hn, le_trans ?_ hp⟩
    rw [pow_succ', mul_left_comm c]
    exact mul_le_mul hζρ.le ih.2 (by positivity) (hσ₀.trans hσρ).le

theorem lower_of_start (hS : Tendsto S atTop atTop) (hα : 0 < α)
    (hd : ∀ s, 1 ≤ s → d s ≤ 11/4) (hc : Comparison α d m C)
    (hm : Moving α d m C) (hs : Start α d m C S) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ i in atTop, ∃ c > (0 : ℝ), ∀ j : ℕ,
      c * ((2 : ℝ)^j * (2^k * S i))^(-(45:ℝ)/16) ≤ C (S i) (2^j * (2^k * S i)) := by
  obtain ⟨c, hc₀, k, hk, hl⟩ := weighted hS hα hc hm hs
    (show (0 : ℝ) < 1/16 by norm_num)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hl, hS.eventually_ge_atTop 1] with i hi hi₁
  refine ⟨c, hc₀, fun j => ?_⟩
  have hw := weight_pos d (S i) (k+j)
  have hj := hi j
  rw [pair, Nat.add_comm k j, pow_add, mul_assoc, Nat.add_comm j k] at hj
  rw [← div_le_iff₀' hw, div_eq_mul_inv, mul_right_comm] at hj
  refine le_trans ?_ hj
  have hR : 0 < S i := zero_lt_one.trans_le hi₁
  have hscale : 2^j * (2^k * S i) = ((2:ℝ)^(k+j)) * S i := by
    rw [Nat.add_comm, pow_add, mul_assoc]
  rw [hscale,Real.mul_rpow (by positivity) hR.le]
  rw [← mul_assoc]
  refine (mul_le_of_le_one_right (show 0 ≤ c * ((2:ℝ)^(k+j))^(-(45:ℝ)/16) by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hi₁ (by norm_num : -(45:ℝ)/16 ≤ 0))).trans ?_
  rw [show -(45:ℝ)/16 = -(11:ℝ)/4 - 1/16 by norm_num, neg_div, sub_eq_add_neg,
    Real.rpow_add (by positivity), Real.rpow_neg (by positivity) (11/4 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (inv_anti₀ hw (weight_le hd hi₁ _))
    (Real.rpow_le_rpow_of_nonpos (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left j k)) (by norm_num : -(1/16:ℝ) ≤ 0))
    (by positivity) (by positivity)) hc₀.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Origin
