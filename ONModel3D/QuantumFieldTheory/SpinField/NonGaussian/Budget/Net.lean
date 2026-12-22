module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Margin
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The net budget of growth/budget.md (6). The margin is chosen before
the long charge loss, the clearance and the long length. Any fixed cost
per long interval and any fixed loss at the two ends are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

open Filter
open scoped Topology

variable {x : ℕ → ℝ} {C η μ c τ d E : ℝ} {k₀ k J N : ℕ} {L : List Segment}

/-- Explicit finite-scale form. Each of the three losses uses at most
one quarter of the gross margin. -/
theorem Selection.net (h : Selection x C η k₀ k J N L) (hg : Growth x C)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hc : μ * ((2 + C) * k₀) = c)
    (hη : 0 ≤ η) (hη₁ : η ≤ μ/48) (hτ : τ ≤ μ/256)
    (hk : longError C k₀ J + d ≤ μ/256 * k)
    (he : endError (x 0) C k₀ k J + E < μ/256 * N) (hN : x N ≤ 7/4 * N) :
    x N - N + μ/256 * N + d * longCount L + E < totalCost x c τ L := by
  have hm := h.margin hg hμ hμ₁ hc hη hη₁ hN
  have hlen := mul_le_mul_of_nonneg_left h.toAdmissible.long_length_le
    (show 0 ≤ μ/256 by positivity)
  have hper := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (longCount L))
  have ht := mul_le_mul_of_nonneg_right hτ
    (show 0 ≤ (k : ℝ) * longCount L by positivity)
  rw [h.toAdmissible.totalCost_eq]
  linarith only [hm, he, hlen, hper, ht]

theorem eventually_linear_gt {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b < r * n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (b / r)]
    with n hn
  exact (div_lt_iff₀' hr).mp hn

/-- Finite errors at the endpoints can depend on all parameters chosen
before N. The coefficient d must be fixed before the long length k. -/
theorem eventually_net (hg : Growth x C) (hc : 0 < c) (hc₁ : c ≤ 1) (hk₀ : 0 < k₀) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (J : ℕ) (d : ℝ), ∀ᶠ k : ℕ in atTop, 0 < k ∧
        ∀ E : ℝ, ∀ᶠ N : ℕ in atTop, x N ≤ 7/4 * N →
          ∃ L, Selection x C η k₀ k J N L ∧
            x N - N + shortRate c C k₀ / 256 * N + d * longCount L + E <
              totalCost x c τ L := by
  have hμ := shortRate_pos hc hg.nonneg hk₀
  have hμ₁ := shortRate_le_one hc₁ hg.nonneg hk₀
  have hr : 0 < shortRate c C k₀ / 256 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < shortRate c C k₀ / 48 by positivity)] with η hη
  filter_upwards [Ioo_mem_nhdsGT hr] with τ hτ
  intro J d
  filter_upwards [eventually_gt_atTop 0, eventually_linear_gt hr (longError C k₀ J + d)]
    with k hk hcost
  refine ⟨hk, fun E => ?_⟩
  filter_upwards [eventually_linear_gt hr (endError (x 0) C k₀ k J + E)] with N he
  intro hN
  obtain ⟨L, hL⟩ := select hg hη.1.le hk₀ hk J N
  exact ⟨L, hL, hL.net hg hμ.le hμ₁ (shortRate_mul c hg.nonneg hk₀) hη.1.le
    hη.2.le hτ.2.le hcost.le he hN⟩

/-- The positive coefficient in (6) depends only on c, C and k₀.
Neither the clearance nor any length beyond k₀ enters its definition. -/
theorem net_budget (hg : Growth x C) (hc : 0 < c) (hc₁ : c ≤ 1) (hk₀ : 0 < k₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, x N ≤ 7/4 * N →
        ∃ L, Admissible x η k₀ k J N L ∧ x N - N + ε * N ≤ totalCost x c τ L := by
  have hμ := shortRate_pos hc hg.nonneg hk₀
  refine ⟨shortRate c C k₀ / 256, by positivity, ?_⟩
  filter_upwards [eventually_net hg hc hc₁ hk₀] with η hη
  filter_upwards [hη] with τ hτ
  intro J
  filter_upwards [hτ J 0] with k hk
  filter_upwards [hk.2 0] with N hN
  intro hx
  obtain ⟨L, hL, hl⟩ := hN hx
  exact ⟨L, hL.toAdmissible, by simpa using hl.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
