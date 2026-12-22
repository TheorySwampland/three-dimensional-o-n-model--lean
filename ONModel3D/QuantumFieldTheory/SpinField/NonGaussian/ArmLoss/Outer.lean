module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The outer estimate in `growth/outer.md`. We only use a five-sixths
record. The comparison of t with τ at the outer endpoint is already one
of the single-arm step estimates. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget Filter

/-- Base-two form of the upper bound P(2^n e₁) ≤ 2^((-3/2+o(1))n). -/
def VisitBound (y : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, y n ≤ (-3/2 + ε) * n + K

variable {x b t y : ℕ → ℝ} {C₀ ε : ℝ}

theorem VisitBound.eventually_neg (hy : VisitBound y) : ∀ᶠ n in atTop, y n < 0 := by
  obtain ⟨K, hK⟩ := hy (1/2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt K
  filter_upwards [eventually_ge_atTop N] with n hn
  linarith only [hK n, hN.trans_le (Nat.cast_le.mpr hn)]

/-- The relation between b and y is log₂ τ = log₂ P − log₂ X + 3n.
A one-sided bound on the tail suffices. A second use of the comparison
at δ = 5/6 removes t without any further restriction on earlier shells. -/
theorem Steps.five_thirds (hs : Steps x b t) (hg : Growth x C₀)
    (hy : VisitBound y) (hb : ∀ᶠ n in atTop, b n ≤ y n - x n + 3 * n) (he : 0 < ε) :
    ∀ᶠ n in atTop, IsRecord x (5/6) n → x n ≤ (5/3 + ε) * n := by
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨K, hK⟩ := hs.outer hg hp
  obtain ⟨C, _, hc⟩ := hs (5/6) (by norm_num) le_rfl
  obtain ⟨L, hL⟩ := hy (ε/2) hp
  obtain ⟨N, hN⟩ := exists_nat_gt ((K + C + L - b 0) / (ε / 2))
  filter_upwards [hb, eventually_ge_atTop N, eventually_gt_atTop 0] with n hbn hn hn'
  intro hr
  have hd := (div_lt_iff₀' hp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have ht := hc.compare n (good_of_record hr hn' le_rfl)
  linarith only [ht, hbn, hL n, hK n hr, hd]

/-- Fixed relaxation used by the two-length budget. -/
theorem Steps.seven_fourths (hs : Steps x b t) (hg : Growth x C₀)
    (hy : VisitBound y) (hb : ∀ᶠ n in atTop, b n ≤ y n - x n + 3 * n) :
    ∀ᶠ n in atTop, IsRecord x (5/6) n → x n ≤ 7/4 * n := by
  have h := hs.five_thirds hg hy hb (by norm_num : (0 : ℝ) < 1/12)
  rwa [show (5/3 + 1/12 : ℝ) = 7/4 by norm_num] at h

theorem Steps.frequently_seven_fourths (hs : Steps x b t) (hg : Growth x C₀)
    (hy : VisitBound y) (hb : ∀ᶠ n in atTop, b n ≤ y n - x n + 3 * n)
    (hr : ∃ᶠ n in atTop, IsRecord x (5/6) n) :
    ∃ᶠ n in atTop, IsRecord x (5/6) n ∧ x n ≤ 7/4 * n :=
  (hr.and_eventually (hs.seven_fourths hg hy hb)).mono fun _ h => ⟨h.1, h.2 h.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
