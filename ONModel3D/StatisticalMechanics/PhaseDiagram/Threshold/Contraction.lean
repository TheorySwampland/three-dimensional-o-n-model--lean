module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict one-site contraction through the explicit cutoff,
continuity/star.md, lines 30–42. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

def cutoff (n : ℕ) : ℝ := n / (6 - (n:ℝ)/(n+2))

variable {n : ℕ}

private theorem denominator_pos (n : ℕ) : 0 < 6 - (n:ℝ)/(n+2) := by
  have h : (n:ℝ)/(n+2) < 1 := (div_lt_one₀ (by positivity)).mpr (by linarith)
  linarith

theorem sixth_lt_cutoff (hn : 0 < n) : (n:ℝ)/6 < cutoff n :=
  div_lt_div_of_pos_left (Nat.cast_pos.mpr hn) (denominator_pos n)
    (sub_lt_self _ (div_pos (Nat.cast_pos.mpr hn) (by positivity)))

theorem contraction {β : ℝ} (hn : 0 < n) (hb : 0 < β) (hc : β ≤ cutoff n)
    (h : (n:ℝ) * gain n (6*β^2) < (n+2 : ℝ) * gain (n+2) (6*β^2)) :
    6*β * gain n (6*β^2) < 1 := by
  have ht : 0 ≤ 6*β^2 := by positivity
  have h₁ := gain_pos hn ht
  have h₂ := gain_pos (show 0 < n+2 by omega) ht
  have hs : (n:ℝ)/(n+2) * gain n (6*β^2) < gain (n+2) (6*β^2) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀' (by positivity)]
    exact h
  have hbound := mul_le_mul_of_nonneg_right ((le_div_iff₀ (denominator_pos n)).mp hc) h₁.le
  by_contra! hge
  have hm := mul_le_mul_of_nonneg_right hge (mul_pos hb h₂).le
  linarith only [gain_step hn ht, mul_lt_mul_of_pos_left hs hb, hbound, hge, hm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
end
