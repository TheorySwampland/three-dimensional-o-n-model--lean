module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Input
import Mathlib.Tactic.Linarith

/-! A late interval on which the second charge halves has a fixed cost times one
logarithm of its length, summable/triangle.md. The remainder of the interval bound
is negligible because a late halving takes arbitrarily many steps. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Ratio (relative)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The remainder of the interval bound is absorbed over a long interval. -/
theorem cost_of_long {C κ S : ℝ} {n : ℕ} (hC : 0 < C) (hκ : 0 < κ) (hn : 2 * C / κ ≤ n)
    (h : κ ≤ C * Real.log (2 + n) * (S + ((1 + n : ℝ) ^ 2)⁻¹)) :
    κ / (2 * C) ≤ Real.log (2 + n) * S := by
  have hlog : Real.log (2 + n) ≤ 1 + n := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + n)
    linarith
  have hsmall : C * Real.log (2 + n) * ((1 + n : ℝ) ^ 2)⁻¹ ≤ κ / 2 := by
    calc
      _ ≤ C * (1 + n) * ((1 + n : ℝ) ^ 2)⁻¹ := by gcongr
      _ = C / (1 + n) := by field_simp
      _ ≤ κ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ hκ).mp hn
        nlinarith
  rw [mul_add] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem halving_of_interval (hg : ∀ n, 0 ≤ relative i j ν n) (hs : Ratio.Steady i j ν)
    (hd : Ratio.Drop i j ν) (hi : Interval i j ν) :
    ∃ μ : ℕ → ℝ, (∀ l, 0 ≤ μ l) ∧ Summable μ ∧ ∃ c > 0, ∃ j₀, ∀ a ≥ j₀, ∀ b > a,
      relative i j ν b ≤ relative i j ν a / 2 →
        c ≤ Real.log (2 + (b - a : ℕ)) * ∑ l ∈ Finset.Ico a b, μ l := by
  obtain ⟨μ, hμ, sμ, C, hC, hi⟩ := hi
  obtain ⟨κ, hκ, hd⟩ := hd
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * C / κ)
  refine ⟨μ, hμ, sμ, κ / (2 * C), by positivity, ?_⟩
  obtain ⟨j₀, hj⟩ := eventually_atTop.mp ((hi.and hd).and (Ratio.long_of_steady hg hs L))
  refine ⟨j₀, fun a ha b hb hu => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hj a ha
  obtain ⟨p, hp, h₂⟩ := h₂ b hb hu
  refine cost_of_long hC hκ (hL.trans ?_) (h₂.trans (h₁ p b hp hb.le))
  have := h₃ b hb hu
  exact_mod_cast (by omega : L ≤ b - a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
