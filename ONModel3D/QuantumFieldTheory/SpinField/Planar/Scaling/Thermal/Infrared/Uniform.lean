module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Line
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose

/-! Turn the two moving-row limits into uniform estimates. The ratio of
the pairing to the history may vary arbitrarily along the rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

variable {α ε σ : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ}

/-- First part of Ir4 (3), uniformly in the inner radius. -/
theorem Moving.increment (h : Moving α d m C) (hc : Comparison α d m C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 1 ≤ r →
      |pair d C r (k+1) - pair d C r k| ≤ ε * history α d m r k := by
  rw [eventually_atTop]
  by_contra! hb
  choose k hk u hu hf using hb
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hn (i : ℕ) : 0 < history α d m (u i) (k i) := by
    refine (hc.nonneg (hu i) _).lt_of_ne fun hz => ?_
    obtain ⟨ha, hb⟩ := hc.pair_eq_zero (hu i) hz.symm
    simpa only [ha, hb, ← hz, sub_zero, abs_zero, mul_zero, lt_self_iff_false] using hf i
  have he := (h u k hu ht hn).1.abs
  obtain ⟨i, hi⟩ := (he.eventually_lt_const (show |(0 : ℝ)| < ε by simpa)).exists
  rw [abs_div, abs_of_pos (hn i), div_lt_iff₀ (hn i)] at hi
  exact (hf i).not_ge hi.le

/-- Second part of (3). If this were false for arbitrarily small
thresholds, use the counterexample at threshold `1 / (i+1)` and step
at least `i` as row `i`. -/
theorem Moving.small_wall (h : Moving α d m C) (hc : Comparison α d m C) (hσ : 0 < σ) :
    ∃ η > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 1 ≤ r →
      0 < history α d m r k → pair d C r k ≤ η * history α d m r k →
      wall d m r (k+1) ≤ σ * history α d m r k := by
  simp only [eventually_atTop]
  by_contra! hb
  choose k hk u hu hn hp hf using fun i : ℕ => hb (1 / ((i : ℝ) + 1)) (by positivity) i
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have he := (h u k hu ht hn).2 (squeeze_zero
    (fun i => div_nonneg (hc.pair_nonneg (hu i) _) (hn i).le)
    (fun i => (div_le_iff₀ (hn i)).mpr (hp i)) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨i, hi⟩ := (he.eventually_lt_const hσ).exists
  exact (hf i).not_ge ((div_lt_iff₀ (hn i)).mp hi).le

/-- Ir4 (4). If a new wall is not small, fixed-ratio comparison and the
contrapositive of `small_wall` control it by the pairing. -/
theorem Moving.contraction (h : Moving α d m C) (hc : Comparison α d m C)
    (hσ : (2 : ℝ)^(-α) ≤ σ) :
    ∃ B₀ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 1 ≤ r →
      history α d m r (k+1) ≤ max (σ * history α d m r k) (B₀ * pair d C r k) := by
  obtain ⟨η, hη, hsmall⟩ := h.small_wall hc ((Real.rpow_pos_of_pos two_pos _).trans_le hσ)
  obtain ⟨D, hD, hg⟩ := id hc
  refine ⟨D / η, div_pos hD hη, ?_⟩
  filter_upwards [hsmall] with k hk r hr
  have hN := hc.nonneg hr k
  have hu := (hg r hr k).2.2
  rcases hN.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at hu ⊢
    exact le_max_of_le_left hu
  rcases le_or_gt (pair d C r k) (η * history α d m r k) with hp | hp
  · rw [history_succ]
    exact le_max_of_le_left (max_le (mul_le_mul_of_nonneg_right hσ hN) (hk r hr hpos hp))
  · apply le_max_of_le_right
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    calc
      _ ≤ D * history α d m r k * η := mul_le_mul_of_nonneg_right hu hη.le
      _ = D * (η * history α d m r k) := by rw [mul_assoc, mul_comm η]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp.le hD.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
