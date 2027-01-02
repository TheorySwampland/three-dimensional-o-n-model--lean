module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The polynomial enlargement of the initial radius and the fixed reduction of the final radius cost an arbitrarily small exponential. The exponent of the separation ratio is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Filter Finset WordJet PowerSeries
open Real (exp)
open scoped Classical Topology

variable {j k P M : ℕ} {α ε H C δ E : ℝ}

theorem scale (ha : α ∈ Set.Ioc (0:ℝ) 1) (he : 0 < ε) (P : ℕ) (_hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, ∀ {l R d : ℕ} {h : ℝ}, 0 < R → 0 < d → 1 ≤ h →
      (l:ℝ) ≤ (j:ℝ)^(P+1)*h → (d:ℝ) ≤ C*R → ((l:ℝ)/R)^α ≤ exp (ε*j)*(h/d)^α := by
  filter_upwards [Relay.Clock.polynomial he C (P+1)] with j hj l R d h hR hd hh hl hu
  have h' := zero_le_one.trans hh
  have hm : (l:ℝ)/R ≤ exp (ε*j)*(h/d) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr hd)]
    refine (mul_le_mul hl hu (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [show (j:ℝ)^(P+1)*h*(C*R) = C*(j:ℝ)^(P+1)*h*R by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj h') (Nat.cast_nonneg _)
  have hs : 1 ≤ exp (ε*j) := Real.one_le_exp_iff.mpr (by positivity)
  refine (Real.rpow_le_rpow (by positivity) hm ha.1.le).trans ?_
  rw [Real.mul_rpow (Real.exp_pos _).le (div_nonneg h' (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hs ha.2).trans_eq (Real.rpow_one _))
    (Real.rpow_nonneg (div_nonneg h' (Nat.cast_nonneg _)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
