module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Read all positive Taylor degrees at once, reserving one power
of the parameter for the variation of the empty history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Real (exp)

variable {C b t x : ℝ} {f : ℕ → ℝ} {n : ℕ}

theorem paid (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : exp (2*C*|t|) ≤ 3/2)
    (hs : HasSum (fun k => f k * t^k) x)
    (hf : ∀ k, |f k| ≤ b * coefficient C n k) :
    |x| ≤ 4*b*exp (2*C*|t| *n) := by
  rw [← Real.norm_eq_abs]
  refine series_price hC hb (abs_nonneg _) hc hs fun k => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf k) (by positivity)

theorem higher (hC : 0 ≤ C) (n k : ℕ) :
    coefficient C n (k+1) ≤ C * ((n:ℝ)+1) * coefficient C (n+1) k := by
  have he : C * ((n:ℝ)+1+k) / ((k:ℝ)+1) ≤ C * ((n:ℝ)+1) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ C * n * k by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (show 0 ≤ coefficient C (n+1) k by
    unfold coefficient; positivity))
  rw [coefficient,coefficient,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,
    ← add_assoc,add_right_comm (n:ℝ) (k:ℝ),pow_succ,← div_div]
  exact le_of_eq (by ring)

theorem variation (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : exp (2*C*|t|) ≤ 3/2)
    (hs : HasSum (fun k => f k * t^k) x)
    (hf : ∀ k, |f k| ≤ b * coefficient C n k) :
    |x - f 0| ≤ 4*(b * (C * ((n:ℝ)+1)) * |t|)*exp (2*C*|t| *↑(n+1:ℕ)) := by
  rw [← hasSum_nat_add_iff' 1,sum_range_one,pow_zero,mul_one] at hs
  have ht : HasSum (fun k => (f (k+1) * t) * t^k) (x - f 0) :=
    hs.congr_fun fun k => by rw [pow_succ',mul_assoc]
  refine paid hC (by positivity) hc ht fun k => ?_
  rw [abs_mul,mul_right_comm _ |t|]
  refine mul_le_mul_of_nonneg_right ((hf _).trans ?_) (abs_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (higher hC n k) hb

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
