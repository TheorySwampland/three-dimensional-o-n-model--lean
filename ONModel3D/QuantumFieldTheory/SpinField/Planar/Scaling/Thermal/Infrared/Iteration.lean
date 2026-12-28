module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Uniform
import Mathlib.Tactic.Linarith

/-! Preservation and iteration of the lower estimate in Ir4 (5). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter

variable {α ζ ρ σ B B₀ : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ}

/-- Ir4 (5). The loss `1 - ρ` can be made arbitrarily small *after*
choosing the comparison factor `B`. -/
theorem step {N N' L L' : ℝ} (hB : 0 < B) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hρ : ρ < 1)
    (hB₀ : B₀ ≤ σ * B) (hL : 0 ≤ L)
    (hg : N' ≤ max (σ * N) (B₀ * L)) (he : |L' - L| ≤ (1 - ρ) / B * N)
    (hn : N ≤ B * L) : N' ≤ B * L' ∧ ρ * L ≤ L' := by
  have hl : L - L' ≤ (1 - ρ) * L := by
    calc
      _ ≤ |L' - L| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ (1 - ρ) / B * (B * L) :=
        he.trans (mul_le_mul_of_nonneg_left hn (div_nonneg (sub_nonneg.mpr hρ.le) hB.le))
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hB.ne']
  have hlow : ρ * L ≤ L' := by linarith only [hl]
  refine ⟨hg.trans ?_, hlow⟩
  calc
    _ ≤ σ * (B * L) := max_le (mul_le_mul_of_nonneg_left hn hσ)
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB₀ hL)
    _ = B * (σ * L) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hσρ hL).trans hlow) hB.le

/-- Choose the comparison factor before the starting index. This order
permits the inner-radius threshold in (6) to depend on that index. -/
theorem Line.weighted (h : Line α d m C) (hζ : 0 < ζ) :
    ∃ c > (0 : ℝ), ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ r : ℝ in atTop, ∀ j : ℕ,
      c * ((2 : ℝ)^j)^(-ζ) ≤ pair d C r (k+j) := by
  obtain ⟨σ, hασ, hσ⟩ := exists_between
    (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) (neg_neg_of_pos h.gap))
  have hσ₀ := (Real.rpow_pos_of_pos two_pos _).trans hασ
  obtain ⟨ρ, hlo, hρ⟩ := exists_between (max_lt hσ
    (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2) (neg_neg_of_pos hζ)))
  obtain ⟨hσρ, hζρ⟩ := max_lt_iff.mp hlo
  obtain ⟨B₀, hB₀, hg⟩ := h.moving.contraction h.comparison hασ.le
  obtain ⟨A, _, c, hc, hstart⟩ := h.start
  let B := max (B₀ / σ) (A / c)
  have hB : 0 < B := lt_max_of_lt_left (div_pos hB₀ hσ₀)
  have hb : B₀ ≤ σ * B := (div_le_iff₀' hσ₀).mp (le_max_left ..)
  have ha : A ≤ B * c := (div_le_iff₀ hc).mp (le_max_right ..)
  have he := h.moving.increment h.comparison (div_pos (sub_pos.mpr hρ) hB)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hg.and he)
  obtain ⟨k, hk, hkn, hs⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((eventually_ge_atTop n).and hstart)).exists
  refine ⟨c, hc, k, hk, ?_⟩
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with r hr hr₁ j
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
    have hL := h.comparison.pair_nonneg hr₁ (k+j)
    obtain ⟨hn, hp⟩ := step hB hσ₀.le hσρ.le hρ hb hL (hg' r hr₁) (he' r hr₁) ih.1
    refine ⟨hn, le_trans ?_ hp⟩
    rw [pow_succ', mul_left_comm c]
    exact mul_le_mul hζρ.le ih.2 (by positivity) (hσ₀.trans hσρ).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
