module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Labels.Clock
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Regular
import Mathlib.Tactic.Linarith

/-! Interior near-records carry comparable physical charge ratios,
with a common constant over every prescribed dyadic separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

variable {l : ℕ} {δ a α H ρ : ℝ}

theorem compared (hl : 4 ≤ l) (ha : 0 < a) (hδ : 12*a ≤ δ)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 0 < H) (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 1 ≤ C ∧ Compared l δ a α H ρ C := by
  obtain ⟨F,hF,hc⟩ := comparison_threshold hl ha hδ hα (by linarith only [hα']) hH hρ hr
  obtain ⟨U,hU,m,hm⟩ := Label.Moment.uniform (by linarith only [hα',hρ]) hr hF
  exact hc hU hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
