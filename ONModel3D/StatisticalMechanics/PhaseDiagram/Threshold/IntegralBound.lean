module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Integrate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Shift
import Mathlib.Tactic.Ring

/-! Compare the shifted series coefficient by coefficient as in
continuity/star.md, lines 24–28. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory

theorem integral_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ k : ℕ, 0 ≤ ∫ x, f x * (g x)^k ∂μ)
    (hc : ∀ k : ℕ, gain (n+2*k) t ≤ gain n t) :
    (∫ x, f x * part (n+2) (t+g x) ∂μ) / (n:ℝ) ≤
      gain n t * ∫ x, f x * part n (t+g x) ∂μ := by
  have hs (m : ℕ) (hm : 0 < m) := integral_shift μ hm ht hf hg (shifted_series hm t)
  refine hasSum_le (fun k => ?_) ((hs (n+2) (Nat.add_pos_left hn 2)).div_const (n:ℝ))
    ((hs n hn).mul_left (gain n t))
  have hpart := part_pos (Nat.add_pos_left hn (2*k)) ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hc k)
    (mul_nonneg (mul_nonneg (coeff_pos hn k).le hpart.le) (hp k)))
  rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div, coeff_shift,
    show n + 2 + 2*k = n + 2*k + 2 by omega, gain,
    ← mul_assoc, ← mul_assoc, mul_right_comm _ (coeff n k), ← div_div,
    div_mul_cancel₀ _ hpart.ne']
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
